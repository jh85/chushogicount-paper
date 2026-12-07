"""Frozen-pilot follow-through: artifact audit, independent replay and development rescue.

Never rewrites pilot outcomes or launches production. A separate development
ledger may recover saved complete games after their construction budget stopped.
"""
import argparse
from collections import Counter
import hashlib
import json
from multiprocessing import Pool
from pathlib import Path
import random
import signal
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from jcsa.feasibility import check_freeze,configure,read_rows,write_json

_ROOT=None
_OUT=None


def init(root,out):
    global _ROOT,_OUT
    _ROOT=Path(root);_OUT=Path(out)
    configure(_ROOT)
    from jcsa import develop
    develop.init()


def check_member(rec):
    from jcsa import full_pilot as fp
    from count.sfen import parse
    start=time.monotonic()
    ok,why=fp.verify(rec['moves'],parse(rec['sfen'])[0],rec['stratum'],rec.get('flag'),fp._ctx['native'],fp._ctx['mate'])
    return dict(seed=rec['seed'],stratum=rec['stratum'],ok=ok,reason=why,
                seconds=time.monotonic()-start,record_sha256=hashlib.sha256(json.dumps(rec,sort_keys=True).encode()).hexdigest())


def check_nonmember(rec, reference=None):
    from jcsa import full_pilot as fp,mate_ending as me
    from jcsa.flag_predecessors import check_flag_predecessors
    from jcsa.mode import mated
    from plan.lanes import lane_ok
    from count.sfen import parse
    from count.sampler import to_sfen
    start=time.monotonic();T=parse(rec['sfen'])[0];reason=rec['reason'];nodes=0
    proof=_OUT/f"negative-{rec['stratum']}-{rec['seed']}.jsonl"
    def checked(board,turn):
        a=fp._ctx['cp'].mated(board,turn)
        b=(reference.mated(board,turn) if reference else
           mated(fp._ctx['mate'],board,turn,None,True,True))
        if a!=b:raise ValueError('independent mate implementations disagree')
        return b
    with proof.open('x') as f:
        def record(node):
            nonlocal nodes
            f.write(json.dumps(node)+'\n');nodes+=1
        if reason=='I10':
            if lane_ok(T):raise ValueError('I10 refutation fails')
        elif reason=='D3a/D3b: no additional F state':
            kind=fp.flag_state_kind(fp._ctx['native'],fp._ctx['mate'],T,tuple(rec['flag']))
            if kind not in ('ineffective','terminal_duplicate'):raise ValueError('flag duplicate refutation fails')
        elif reason=='complete flag predecessor mate refutation':
            result=check_flag_predecessors(T,tuple(rec['flag']),fp._ctx['native'],fp._ctx['cp'],fp._ctx['mate'],record)
            if result['verdict']!='refuted' or not result['exhausted']:raise ValueError('flag proof fails')
            if result['proof_sha256']!=rec['flag_proof']['proof_sha256']:raise ValueError('flag proof transcript differs')
        elif reason in ('complete one-ply mate refutation','complete two-ply mate refutation'):
            if me._E is None:me._init(sampler=False)
            for P,mv in me.legal_predecessors(T,'W',fp._ctx['cp']):
                pm=checked(P,'W');record(dict(depth=1,sfen=to_sfen(P,'w'),move=mv,mated=pm))
                if pm:continue
                if reason=='complete one-ply mate refutation':raise ValueError('un-mated predecessor contradicts proof')
                for Q,mq in me.legal_predecessors(P,'B',fp._ctx['cp']):
                    if not any(p==('B','K') for p in Q.values()):
                        record(dict(depth=2,sfen=to_sfen(Q),move=mq,royals_lost=True));continue
                    qm=checked(Q,'B');record(dict(depth=2,sfen=to_sfen(Q),move=mq,mated=qm))
                    if not qm:raise ValueError('un-mated two-ply chain contradicts proof')
        else:
            raise ValueError('unknown nonmembership reason: '+reason)
    return dict(seed=rec['seed'],stratum=rec['stratum'],ok=True,nodes=nodes,reason=reason,
                proof_sha256=hashlib.sha256(proof.read_bytes()).hexdigest(),seconds=time.monotonic()-start)


def rescue(rec,budget=180):
    """Untrusted checkpoints only become certificates after complete native replay."""
    from jcsa import full_pilot as fp,develop
    from count.sfen import parse,INITIAL
    start=time.monotonic();T=parse(rec['sfen'])[0]
    out={k:rec[k] for k in ('seed','stratum','sfen')}
    if rec.get('flag'):out['flag']=rec['flag']
    out.update(outcome='unresolved',reason='no verified saved complete history',development_only=True)
    paths=([Path(p) for p in rec['_checkpoint_paths']] if '_checkpoint_paths' in rec else
           (_ROOT/'pilot/classification').glob(f"traces-*/candidates/{rec['stratum']}-{rec['seed']}/*.json"))
    candidates=sorted(paths,
                      key=lambda p:p.stat().st_mtime_ns,reverse=True)
    attempted=[];seen=set()
    def alarm(*_):raise fp.WorkTimeout()
    signal.signal(signal.SIGALRM,alarm);signal.setitimer(signal.ITIMER_REAL,budget)
    try:
        for path in candidates:
            raw=path.read_bytes();saved=json.loads(raw)
            if saved.get('certified') is not False:raise ValueError('checkpoint lacks explicit untrusted marker')
            if hashlib.sha256(json.dumps(saved,sort_keys=True).encode()).hexdigest()!=path.stem:
                raise ValueError('checkpoint content digest differs')
            if (saved['sfen'],saved['stratum'],saved['seed_board'])!=(rec['sfen'],rec['stratum'],rec['seed']):
                raise ValueError('checkpoint target identity differs')
            moves=saved['moves'];key=tuple(moves)
            if key in seen:continue
            seen.add(key)
            detail=dict(file=str(path),sha256=hashlib.sha256(raw).hexdigest())
            attempted.append(detail)
            def prefix(length):
                # A bad longer game may already have reached the requested
                # terminal state. The certificate is then the independently
                # replayed prefix, never any move after that ending.
                if not 0<=length<len(moves):return None
                game=moves[:length]
                try:
                    fp._ctx['native'].position(INITIAL,game)
                    board,turn,_=parse(fp._ctx['native'].sfen())
                except (AssertionError,ValueError) as e:
                    detail.setdefault('prefix_forward_errors',[]).append(dict(length=length,error=repr(e)))
                    return None
                if board!=T or turn!='B':return None
                ok,why=fp.verify(game,T,rec['stratum'],rec.get('flag'),fp._ctx['native'],fp._ctx['mate'])
                detail.setdefault('prefix_checks',[]).append(dict(length=length,ok=ok,reason=why))
                return game if ok else None
            game=None
            try:mates=fp._ctx['cp'].mates(moves)
            except ValueError as e:
                detail.update(rejected='JCSA-illegal move',ply=e.args[0]);game=prefix(e.args[0])
            else:
                early=[i for i in mates if i<len(moves)]
                if early:
                    detail.update(rejected='early mate',first_ply=early[0]);game=prefix(early[0])
                else:
                    ok,why=fp.verify(moves,T,rec['stratum'],rec.get('flag'),fp._ctx['native'],fp._ctx['mate'])
                    detail.update(native_ok=ok,native_reason=why)
                    if ok:game=moves
                    elif why.startswith(('termination before ply ','illegal at ply ')):
                        game=prefix(int(why.rsplit(' ',1)[1]))
            if game is not None:
                terminal=fp.state_view(fp._ctx['native'],fp._ctx['mate'],T,flag=rec.get('flag'))[0]
                out.update(outcome='certified',moves=game,terminal=terminal,canonical_flag=None if terminal else rec.get('flag'),
                           route='saved-history-replay',candidate_sha256=detail['sha256'],prefix_length=len(game))
                break
    except fp.WorkTimeout:
        out['reason']='development replay budget exhausted';develop.reset()
    except Exception as e:
        out.update(reason='development replay exception',error=repr(e));develop.reset()
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    out.update(seconds=time.monotonic()-start,candidates_found=len(candidates),attempts=attempted)
    return out


def projections(summary):
    """Planning diagnostics at measured point rates, never a confidence claim."""
    from jcsa.full_bracket import interval_counts
    from jcsa.decimal_bracket import bracket
    from jcsa.ending_allowance import allowance
    from jcsa.production_design import N_LOOKS,F_SIZE,T_SIZE,plan
    rates=summary['counts'];runtime=summary['runtime'];result=[]
    for n in N_LOOKS:
        sizes=dict(nonterm=n,flagsj=F_SIZE,term=T_SIZE);counts={}
        for s,total in sizes.items():
            old=rates[s];den=sum(old.values())
            c=old.get('certified',0)*total//den;r=old.get('unreachable',0)*total//den
            counts[s]=dict(certified=c,unreachable=r,unresolved=total-c-r)
        interval=interval_counts(counts)
        cn,ct=(int(interval['exact_candidate_counts'][s]) for s in ('nonterm','term'))
        sequential=bracket(counts,cn,ct,ending_allowance=allowance(),
                           tail_allocations=dict(nonterm='.00012',flagsj='.00025',term='.00025',static_mu='.00025'))
        result.append(dict(sample_sizes=sizes,counts_at_pilot_point_rates=counts,
                           projected_interval=sequential['interval_scaled_1e164'],projected_three_digits=sequential['three_digits'],
                           single_fixed_size_comparison=interval['interval_scaled_1e164'],
                           worker_hours=sum(sizes[s]*runtime[s]['mean_seconds'] for s in sizes)/3600))
    return dict(scope='point-rate resource/precision forecasts; not intervals for observed main samples or power guarantees',
                conditional_alpha_design=plan(),rows=result)


def run(root,out,workers,replay_per_stratum):
    configure(root)
    from jcsa.audit_pilot import audit
    from jcsa.decimal_bracket import bracket
    from jcsa.ending_allowance import allowance
    config=check_freeze(root)
    audited=audit(root);write_json(out/'artifact-audit.json',audited)
    original=json.loads((root/'pilot/final-summary.json').read_text())
    if original['counts']!=audited['counts']:raise ValueError('frozen and independent summaries disagree')
    rows=read_rows(root/'pilot/classification/outcomes.jsonl')
    cn,ct=(int(audited['exact_candidate_counts'][s]) for s in ('nonterm','term'))
    write_json(out/'decimal-interval.json',bracket(audited['counts'],cn,ct,ending_allowance=allowance()))
    rng=random.Random(2026111704);selected={}
    for s in ('nonterm','flagsj','term'):
        candidates=sorted((r for r in rows if r['stratum']==s and r['outcome']=='certified'),key=lambda r:r['seed'])
        for r in rng.sample(candidates,min(replay_per_stratum,len(candidates)))+sorted(candidates,key=lambda r:len(r['moves']),reverse=True)[:3]:
            selected[r['stratum'],r['seed']]=r
    for r in rows:
        if r['stratum']=='flagsj' and r['outcome']=='certified' and r['terminal']:
            selected[r['stratum'],r['seed']]=r
    negatives=[r for r in rows if r['outcome']=='unreachable']
    unresolved=[r for r in rows if r['outcome']=='unresolved']
    write_json(out/'replay-selection.json',dict(seed=2026111704,selected=[list(k) for k in selected],
                                              extra='three longest per stratum and all induced-terminal flags',negative_proofs=len(negatives)))
    with Pool(workers,initializer=init,initargs=(str(root),str(out))) as pool:
        for filename,fn,jobs in [('member-replay.jsonl',check_member,list(selected.values())),
                                 ('nonmember-replay.jsonl',check_nonmember,negatives)]:
            with (out/filename).open('x') as f:
                for i,r in enumerate(pool.imap_unordered(fn,jobs),1):
                    f.write(json.dumps(r)+'\n');f.flush()
                    if not r['ok']:raise ValueError(r)
                    write_json(out/'status.json',dict(phase=filename,completed=i,planned=len(jobs),observed_unix=time.time()))
        # Separate development after the fixed validation audit, never replacement outcomes.
        with (out/'development-rescues.jsonl').open('x') as f:
            for i,r in enumerate(pool.imap_unordered(rescue,unresolved),1):
                f.write(json.dumps(r)+'\n');f.flush()
                print('development checkpoint',r['stratum'],r['seed'],r['outcome'],flush=True)
                write_json(out/'status.json',dict(phase='development_checkpoint_replay',completed=i,planned=len(unresolved),observed_unix=time.time()))
    write_json(out/'production-point-forecasts.json',projections(original))
    write_json(out/'complete.json',dict(audited_pilot_samples=len(rows),member_histories_replayed=len(selected),
                                      nonmember_proofs_replayed=len(negatives),development_cases=len(unresolved),
                                      production_started=False,requires_assessment='fresh performance and forecast do not automatically authorize scientific readiness'))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,required=True);ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--workers',type=int,default=4);ap.add_argument('--replay-per-stratum',type=int,default=40)
    ap.add_argument('--wait',action='store_true')
    a=ap.parse_args();root=a.root.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
    if a.workers<1 or a.replay_per_stratum<0:ap.error('invalid worker or replay count')
    start=time.monotonic()
    while not (root/'pilot/final-summary.json').exists() or json.loads((root/'status.json').read_text())['phase']!='complete':
        if not a.wait:raise ValueError('frozen pilot is incomplete')
        if time.monotonic()-start>8*3600:raise TimeoutError('waiting for validation exceeded eight hours')
        memory=root/'service-memory.json'
        if memory.exists() and json.loads(memory.read_text()).get('final'):
            raise RuntimeError('validation supervisor exited without a completed pilot')
        write_json(out/'status.json',dict(phase='waiting_for_frozen_validation',observed_unix=time.time()))
        time.sleep(10)
    write_json(out/'status.json',dict(phase='audit_and_replay',started_unix=time.time()))
    try:run(root,out,a.workers,a.replay_per_stratum)
    except BaseException as e:
        write_json(out/'status.json',dict(phase='failed',error=repr(e),observed_unix=time.time()));raise
    write_json(out/'status.json',dict(phase='complete',finished_unix=time.time(),production_started=False))


if __name__=='__main__':main()
