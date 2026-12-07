"""Bounded complete two-ply audit of one development N or effective F target.

Normal exhaustion alone can refute. An un-mated chain is not a proof game.
Every node is saved; Python/native mate checks audit all P and a fixed Q stride.
Uses the existing complete retraction, without a geometric prefix restriction.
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


class NodeBudget(BaseException):pass


def incoming(rec,target,cp,native=None):
    """All possible last moves, with the F restriction checked forward natively."""
    from jcsa import mate_ending as me,full_pilot as fp
    if rec['stratum']=='nonterm':
        for p,move in me.legal_predecessors(target,'W',cp):yield p,move,None
    elif rec['stratum']=='flagsj':
        from jcsa.flag_predecessors import legal_flag_predecessors
        if native is None or not rec.get('flag'):raise ValueError('F audit requires a native engine and flag')
        # Effectiveness is determined outside mate testing; both continuing and
        # induced-terminal F states are included. D3 duplicates are not F targets.
        flag=tuple(rec['flag'])
        for p,move,fl in legal_flag_predecessors(target,flag,native,cp):yield p,move,fl
    else:raise ValueError('only N/F predecessor completeness is established here')


def audit(rec,cp,mate,budget,max_q,directory,audit_stride=100,native=None):
    from jcsa import mate_ending as me,full_pilot as fp
    from jcsa.mode import mated
    from count.sfen import parse,INITIAL
    from count.sampler import to_sfen
    T=parse(rec['sfen'])[0]
    if rec['stratum'] not in ('nonterm','flagsj') or not all(any(p==(s,'K') for p in T.values()) for s in 'BW'):
        raise ValueError('two-ply N/F audit requires both sides to retain a royal')
    if rec['stratum']=='nonterm' and T==parse(INITIAL)[0]:raise ValueError('initial target needs its zero-ply certificate, not predecessor pruning')
    if rec['stratum']=='flagsj':
        if native is None or not rec.get('flag'):raise ValueError('F audit requires a native engine and flag')
        kind=fp.flag_state_kind(native,mate,T,tuple(rec['flag']))
        if kind not in ('continuing','induced_terminal'):raise ValueError('target is a D3 duplicate, not an additional F state')
    if audit_stride<1 or max_q<0 or budget<=0:raise ValueError('invalid budget or audit stride')
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=False)
    start=time.monotonic();np=nq=checked=ended_q=0
    out={k:rec[k] for k in ('seed','stratum','sfen')}
    if rec.get('flag'):out['flag']=rec['flag']
    out.update(outcome='unresolved',exhausted=False,scope='development audit; chain witnesses are not reachability certificates')
    proof=directory/'nodes.jsonl.gz'
    def alarm(*_):raise fp.WorkTimeout()
    signal.signal(signal.SIGALRM,alarm);signal.setitimer(signal.ITIMER_REAL,budget)
    try:
        if me._E is None:me._init(sampler=False)
        with gzip.open(proof,'xt') as f:
            for P,mv,after_flag in incoming(rec,T,cp,native):
                np+=1
                pm=cp.mated(P,'W')
                py=mated(mate,P,'W',None,True,True);checked+=1
                if pm!=py:raise ValueError('P mate implementations disagree')
                node=dict(kind='P',index=np,sfen=to_sfen(P,'w'),move=mv,cpp_mated=pm,python_mated=py)
                if rec['stratum']=='flagsj':node['after_flag']=after_flag
                f.write(json.dumps(node)+'\n')
                if pm:continue
                for Q,mq in me.legal_predecessors(P,'B',cp):
                    if not any(p==('B','K') for p in Q.values()):
                        ended_q+=1
                        f.write(json.dumps(dict(kind='Q_ended',parent=np,sfen=to_sfen(Q),move=mq,reason='royalslost'))+'\n')
                        continue
                    if nq>=max_q:raise NodeBudget()
                    nq+=1
                    qm=cp.mated(Q,'B');py=None
                    if nq%audit_stride==0 or not qm:
                        py=mated(mate,Q,'B',None,True,True);checked+=1
                        if qm!=py:raise ValueError('Q mate implementations disagree')
                    f.write(json.dumps(dict(kind='Q',parent=np,index=nq,sfen=to_sfen(Q),move=mq,cpp_mated=qm,python_mated=py))+'\n')
                    if not qm:
                        out.update(reason='un-mated two-ply chain found',witness=dict(p_sfen=to_sfen(P,'w'),p_move=mv,q_sfen=to_sfen(Q),q_move=mq))
                        break
                    if nq%1000==0:
                        f.flush()
                        from jcsa.feasibility import write_json
                        write_json(directory/'progress.json',dict(n_p=np,n_q=nq,python_checks=checked,seconds=time.monotonic()-start,interim=True))
                else:continue
                break
            else:
                reason='complete flag two-ply mate refutation' if rec['stratum']=='flagsj' else 'complete two-ply mate refutation'
                out.update(outcome='unreachable',exhausted=True,reason=reason)
    except NodeBudget:
        out.update(reason='node budget exhausted')
    except fp.WorkTimeout:
        out.update(reason='wall-time budget exhausted')
    except Exception as e:
        out.update(reason='audit exception',error=repr(e))
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    out.update(n_p=np,n_q=nq,royals_lost_q_excluded=ended_q,python_checks=checked,python_q_stride=audit_stride,
               seconds=time.monotonic()-start,proof_file=str(proof),
               proof_sha256=hashlib.sha256(proof.read_bytes()).hexdigest() if proof.exists() else None)
    (directory/'outcome.json').write_text(json.dumps(out,indent=2)+'\n')
    return out


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--records',type=Path,required=True);ap.add_argument('--seed',type=int,required=True)
    ap.add_argument('--budget',type=float,default=1800);ap.add_argument('--max-q',type=int,default=2000000)
    ap.add_argument('--audit-stride',type=int,default=100);ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--engine-root',type=Path,required=True,help='existing frozen validation root for pinned binaries')
    a=ap.parse_args()
    from jcsa.feasibility import check_freeze,configure
    check_freeze(a.engine_root.resolve());configure(a.engine_root.resolve())
    from jcsa import develop,full_pilot as fp,mate_ending as me
    rec=next(r for r in map(json.loads,a.records.read_text().splitlines()) if r['seed']==a.seed)
    develop.init()
    try:
        result=audit(rec,fp._ctx['cp'],fp._ctx['mate'],a.budget,a.max_q,a.out,a.audit_stride,fp._ctx['native'])
        print(json.dumps({k:v for k,v in result.items() if k!='witness'},indent=2),flush=True)
    finally:
        for obj in list(fp._ctx.values())+([me._E] if me._E else []):
            if hasattr(obj,'p'):
                try:obj.p.kill();obj.p.wait()
                except ProcessLookupError:pass


if __name__=='__main__':main()
