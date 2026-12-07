"""Regenerate a complete two-ply refutation and independently check every mate.

The archived enumeration is compared node for node, including normal exhaustion.
A timeout, missing node or disagreement cannot verify a negative certificate.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import signal
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))


def replay(record,cp,mate,directory,budget=3600,native=None,proof_file=None,reference=None):
    from jcsa import mate_ending as me,full_pilot as fp
    from jcsa.mode import mated
    from jcsa.feasibility import write_json
    from jcsa.complete_two_ply import incoming
    from count.sfen import parse,INITIAL
    from count.sampler import to_sfen
    if record.get('outcome')!='unreachable' or record.get('exhausted') is not True:
        raise ValueError('only a normally exhausted negative certificate can be replayed')
    reasons={'nonterm':'complete two-ply mate refutation','flagsj':'complete flag two-ply mate refutation'}
    if record.get('reason')!=reasons.get(record['stratum']):
        raise ValueError('wrong proof kind')
    if budget<=0:raise ValueError('positive replay budget required')
    target=parse(record['sfen'])[0]
    if (record['stratum']=='nonterm' and target==parse(INITIAL)[0]) or not all(any(p==(s,'K') for p in target.values()) for s in 'BW'):
        raise ValueError('invalid two-ply target')
    if record['stratum']=='flagsj':
        if native is None or not record.get('flag'):raise ValueError('F replay requires native engine and flag')
        if fp.flag_state_kind(native,mate,target,tuple(record['flag'])) not in ('continuing','induced_terminal'):
            raise ValueError('target is not an additional F state')
    proof=Path(record['proof_file'] if proof_file is None else proof_file)
    if hashlib.sha256(proof.read_bytes()).hexdigest()!=record['proof_sha256']:
        raise ValueError('archived transcript checksum mismatch')
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=False)
    start=time.monotonic();n_p=n_q=ended=0
    backend = 'Python/native' if reference is None else 'batched reference engine'
    result=dict(seed=record['seed'],stratum=record['stratum'],sfen=record['sfen'],
                verified=False,source_proof_sha256=record['proof_sha256'],source_proof_file=str(proof),
                scope=f'complete transcript regeneration and independent {backend} mate check on every viable node')
    if record.get('flag'):result['flag']=record['flag']
    def alarm(*_):raise fp.WorkTimeout()
    signal.signal(signal.SIGALRM,alarm);signal.setitimer(signal.ITIMER_REAL,budget)
    try:
        if me._E is None:me._init(sampler=False)
        with gzip.open(proof,'rt') as archived,(directory/'checks.jsonl').open('x') as output:
            def check_node(expected,board,turn):
                saved=json.loads(next(archived))
                if any(saved.get(k)!=v for k,v in expected.items()):
                    raise ValueError('regenerated node differs from archived enumeration')
                if expected['kind']!='Q_ended':
                    if reference is None:
                        verdict = mated(mate,board,turn,None,True,True)
                        expected['python_mated'] = verdict
                    else:
                        verdict = reference.mated(board,turn)
                        expected['reference_mated'] = verdict
                    if verdict!=expected['cpp_mated']:raise ValueError('independent mate tests disagree')
                output.write(json.dumps(expected)+'\n');output.flush()
            for predecessor,move,after_flag in incoming(record,target,cp,native):
                n_p+=1;pm=cp.mated(predecessor,'W')
                node=dict(kind='P',index=n_p,sfen=to_sfen(predecessor,'w'),move=move,cpp_mated=pm)
                if record['stratum']=='flagsj':node['after_flag']=list(after_flag)
                check_node(node,predecessor,'W')
                if pm:continue
                for earlier,first_move in me.legal_predecessors(predecessor,'B',cp):
                    if not any(p==('B','K') for p in earlier.values()):
                        ended+=1
                        check_node(dict(kind='Q_ended',parent=n_p,sfen=to_sfen(earlier),move=first_move,reason='royalslost'),earlier,'B')
                        continue
                    n_q+=1;qm=cp.mated(earlier,'B')
                    check_node(dict(kind='Q',parent=n_p,index=n_q,sfen=to_sfen(earlier),move=first_move,cpp_mated=qm),earlier,'B')
                    if not qm:raise ValueError('un-mated chain contradicts refutation')
                    if n_q%1000==0:
                        write_json(directory/'progress.json',dict(n_p=n_p,n_q=n_q,seconds=time.monotonic()-start,interim=True))
            if archived.readline():raise ValueError('archive contains unregenerated trailing nodes')
            if (n_p,n_q,ended)!=(record['n_p'],record['n_q'],record['royals_lost_q_excluded']):
                raise ValueError('regenerated totals differ')
        result.update(verified=True,reason='full transcript and all independent mate checks passed')
    except fp.WorkTimeout:
        result['reason']='replay budget exhausted; certificate not verified'
    except Exception as error:
        result.update(reason='replay failed; certificate not verified',error=repr(error))
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    result.update(n_p=n_p,n_q=n_q,royals_lost_q_excluded=ended,seconds=time.monotonic()-start)
    checks=directory/'checks.jsonl'
    if checks.exists():result['checks_sha256']=hashlib.sha256(checks.read_bytes()).hexdigest()
    write_json(directory/'result.json',result)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',type=Path,required=True)
    parser.add_argument('--proof-file',type=Path,help='relocated archive transcript; original digest must still match')
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--engine-root',type=Path,required=True)
    parser.add_argument('--budget',type=float,default=3600)
    parser.add_argument('--batched-reference',action='store_true',help='use the pinned stand-alone JCSA reference checker for every regenerated mate test')
    args=parser.parse_args()
    from jcsa.feasibility import check_freeze,configure,write_json
    check_freeze(args.engine_root.resolve());configure(args.engine_root.resolve())
    from jcsa import develop,full_pilot as fp,mate_ending as me
    from jcsa.native_audit import NativeAudit
    develop.init()
    reference = NativeAudit() if args.batched_reference else None
    try:
        result=replay(json.loads(args.record.read_text()),fp._ctx['cp'],fp._ctx['mate'],args.out,args.budget,fp._ctx['native'],args.proof_file,reference)
        write_json(args.out/'provenance.json',dict(engine_manifest_sha256=hashlib.sha256((args.engine_root/'freeze.json').read_bytes()).hexdigest(),
                   record_sha256=hashlib.sha256(args.record.read_bytes()).hexdigest(),
                   source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=sys.version))
        print(json.dumps(result,indent=2),flush=True)
        if not result['verified']:raise SystemExit(1)
    finally:
        if reference is not None:
            reference.close()
        for obj in list(fp._ctx.values())+([me._E] if me._E else []):
            if hasattr(obj,'p'):
                try:obj.p.kill();obj.p.wait()
                except ProcessLookupError:pass


if __name__=='__main__':main()
