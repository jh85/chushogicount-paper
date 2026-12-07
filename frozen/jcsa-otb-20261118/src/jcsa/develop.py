#!/usr/bin/env python3
"""Traced, bounded reclassification of development residuals; never validation data.
Uses saved targets directly, avoiding per-worker sampler construction. No capped
F/T enumeration is a refutation. All certificates get independent native replay.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import sys
import time
import traceback
from multiprocessing import Pool
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from jcsa import full_pilot as fp


def init():
    fp.restart_engines()


def reset():
    from jcsa import mate_ending as me
    for obj in list(fp._ctx.values()) + ([me._E] if me._E else []):
        if hasattr(obj, 'p'):
            if obj.p.poll() is None:
                obj.p.kill()
            obj.p.wait()
    me._E = None
    fp.restart_engines()


def records(suite):
    base = Path('runs/baseline-20261116')
    pilot = [r for r in map(json.loads, (base/'feasibility.jsonl').open()) if r['outcome']=='unresolved']
    historical = [r for r in map(json.loads, (base/'unresolved.jsonl').open())]
    want = {r['seed']: r for r in historical}
    if suite in ('all', 'historical'):
        for line in open('runs/estimate_seed192_400000_40000_24000_40000j.jsonl'):
            r = json.loads(line)
            if r['stratum']=='nonterm' and r['seed'] in want:
                yield dict(r, development_source='G13b', prior=want[r['seed']])
    if suite in ('all', 'pilot'):
        for r in pilot:
            yield dict(r, development_source='feasibility', prior={k: v for k,v in r.items() if k!='moves'})


def classify(rec, trace, tail_limit):
    from count.sfen import parse
    from count.sampler import to_sfen
    from plan.moves import usi_sq
    from plan.mateplan import MatePlanner, PRED_STRATEGIES, plan_d13, relax_d13
    from plan.planner import PlannerError, Repetition
    from plan.flags import realizable_flags
    from jcsa import mate_ending as me
    cp, eng = fp._ctx['cp'], fp._ctx['eng']
    native, mate = fp._ctx['native'], fp._ctx['mate']
    T = parse(rec['sfen'])[0]
    flag = tuple(rec['flag']) if rec.get('flag') else None
    stratum = rec['stratum']
    def candidate(payload):
        trace(dict(event='candidate_saved_before_verification', **payload))
    def verify(game):
        if rec.get('_batch_native_verification'):
            from jcsa.native_audit import NativeAudit
            if 'reference_audit' not in fp._ctx:fp._ctx['reference_audit']=NativeAudit()
            trace(dict(event='verification_start',backend='independent_reference_cpp',plies=len(game)))
            return fp._ctx['reference_audit'].verify(game,T,stratum,flag)
        trace(dict(event='verification_start',backend='independent_native',plies=len(game)))
        return fp.verify(game,T,stratum,flag,native,mate)
    if me._E is None:
        me._init(sampler=False)
    from plan.lanes import lane_ok
    if not lane_ok(T):
        return dict(outcome='unreachable',reason='I10')
    cpp_seen=set()
    def cpp_attempt(base,turn,tail=()):
        from jcsa.cpp_construct import games
        for prefix,info in games(base,cp,turn,trace):
            game=prefix+list(tail)
            if rec.get('_deduplicate_cpp'):
                key=tuple(game)
                if key in cpp_seen:
                    trace(dict(event='cpp_duplicate_skipped',**info))
                    continue
                cpp_seen.add(key)
            candidate(dict(moves=game,route='cpp',turn='B',**info))
            try:
                mates=cp.mates(game)
            except ValueError as e:
                trace(dict(event='cpp_candidate_rejected',reason='JCSA-illegal move',ply=e.args[0]))
                continue
            early=[i for i in mates if i<len(game)]
            if early:
                trace(dict(event='cpp_candidate_rejected',reason='early mate',first_ply=early[0]))
                continue
            ok,why=verify(game)
            trace(dict(event='independent_verify',route='cpp',ok=ok,reason=why))
            if ok:
                return dict(outcome='certified',moves=game,terminal=fp.state_view(native,mate,T,flag=flag)[0],route='cpp',**info)
        return None
    if stratum == 'flagsj':
        kind = fp.flag_state_kind(native, mate, T, flag)
        if kind in ('terminal_duplicate', 'ineffective'):
            trace(dict(event='terminal_flag' if kind=='terminal_duplicate' else 'ineffective_flag', kind=kind))
            return dict(outcome='unreachable', reason='D3a/D3b: no additional F state', flag_state_kind=kind)
        if kind == 'induced_terminal':
            trace(dict(event='flag_induced_mate', convention='D3b: distinct terminal state'))
        if rec.get('_complete_flag_refutations'):
            from jcsa.flag_predecessors import check_flag_predecessors
            trace(dict(event='flag_predecessor_audit_start'))
            proof=check_flag_predecessors(T,flag,native,cp,mate,
                                         lambda node:trace(dict(event='flag_predecessor_audit_node',**node)))
            trace(dict(event='flag_predecessor_audit_result',**proof))
            if proof['verdict']=='refuted':
                return dict(outcome='unreachable',reason='complete flag predecessor mate refutation',flag_proof=proof)
    options = {name: True for name in ('cache_approach','repair_placement','protect_files','preserve_captures','late_royals')
               if rec.get('_'+name)}
    if rec.get('_relax_cages'):
        options['strict_cages']=False
    if rec.get('_file_order'):
        options['file_order']=rec['_file_order']
    PRED_STRATEGIES=tuple((s,dict(kw,**options)) for s,kw in PRED_STRATEGIES)
    if stratum == 'nonterm':
        if rec.get('_cpp_first'):
            result=cpp_attempt(T,'B')
            if result is not None:
                return result
        start = time.monotonic()
        r = me.retract(T, cp)
        trace(dict(event='one_ply', result=r, seconds=time.monotonic()-start))
        if r[0] == 'unreachable':
            return dict(outcome='unreachable', reason='complete one-ply mate refutation', retract=r)
        if rec.get('_two_ply_first'):
            r2=me.retract2(T,cp,max_q=20000)
            trace(dict(event='two_ply',kind=r2[0]))
            if r2[0]=='unreachable':
                return dict(outcome='unreachable',reason='complete two-ply mate refutation',retract2=r2)
            if r2[0]=='reachable' or (r2[0]=='budget' and rec.get('_two_ply_witnesses',1)>1):
                witnesses=[tuple(r2[1:])] if r2[0]=='reachable' else []
                if rec.get('_two_ply_witnesses',1)>1:
                    alternatives=me.chains2(T,cp,max_q=20000,k=rec['_two_ply_witnesses'],
                                            per_p=2,royal_first=True,royal_only=r2[0]=='budget')
                    seen_q={frozenset(witness[1][0].items()) for witness in witnesses}
                    for witness in alternatives:
                        key=frozenset(witness[1][0].items())
                        if key not in seen_q:
                            witnesses.append(witness);seen_q.add(key)
                        if len(witnesses)>=rec['_two_ply_witnesses']:
                            break
                # Put the existing two-ply witness before the expensive full
                # construction cascade; exhaustion still means unresolved.
                for (P,mv),(Q,mq) in witnesses:
                    for seed,kw0 in [(0,dict(haven=True,shield=True)),(1,dict(haven=True)),
                                 (0,dict(strategy='deps',defer=True,park=True,haven=True)),(101,dict(strategy='edge',defer=True))]:
                        kw=dict(kw0,**options)
                        trace(dict(event='q2_start',seed=seed,strategy=kw,moves=[mq,mv]))
                        p=MatePlanner(Q,eng,cp=cp,seed=seed,end_turn='B',**kw)
                        try:
                            game=p.run()+[mq,mv]
                        except Exception as e:
                            trace(dict(event='q2_failure',error=repr(e),phase=p.phase,plies=len(p.moves),
                                       traceback=traceback.format_exc() if not isinstance(e,(PlannerError,Repetition)) else None))
                            continue
                        candidate(dict(moves=game,route='q2-first',turn='B',seed=seed,strategy=kw))
                        ok,why=verify(game)
                        trace(dict(event='independent_verify',ok=ok,reason=why))
                        if ok:
                            return dict(outcome='certified',moves=game,terminal=fp.state_view(native,mate,T)[0],route='q2-first',strategy=kw,attempt_seed=seed)
        if rec.get('_relax_cages'):
            # Only the side to move can be terminal under D13. Try royal havens
            # before the repeated baseline failures, including on caged targets.
            prefix=[(0,dict(haven=True)),(1,dict(haven=True)),
                    (0,dict(haven=True,strategy='deps',defer=True,park=True)),
                    (0,dict(haven=True,shield=True))]
            for seed,kw in prefix:
                kw.update(strict_cages=False,cache_approach=rec.get('_cache_approach',False),
                          repair_placement=rec.get('_repair_placement',False),
                          protect_files=rec.get('_protect_files',False),preserve_captures=rec.get('_preserve_captures',False))
                kw.update(options)
                trace(dict(event='prefix_start',seed=seed,strategy=kw))
                p=MatePlanner(T,eng,cp=cp,seed=seed,end_turn='B',**kw)
                try:
                    moves=p.run()
                except Exception as e:
                    trace(dict(event='prefix_failure',seed=seed,strategy=kw,error=repr(e),phase=p.phase,plies=len(p.moves)))
                    continue
                candidate(dict(moves=moves,route='haven-prefix',turn='B',seed=seed,strategy=kw))
                ok,why=verify(moves)
                trace(dict(event='independent_verify',ok=ok,reason=why))
                if ok:
                    return dict(outcome='certified',moves=moves,terminal=fp.state_view(native,mate,T)[0],route='haven-prefix',strategy=kw,attempt_seed=seed)
        # Preserve the historical construction; now every attempted strategy is logged.
        res = plan_d13(T, cp, eng, pipeline='v2', trace=trace, planner_options=options, candidate=candidate)
        if res['ok']:
            ok, why = verify(res['moves'])
            trace(dict(event='independent_verify', ok=ok, reason=why))
            if ok:
                return dict(outcome='certified', moves=res['moves'], terminal=fp.state_view(native,mate,T)[0], route=res['route'])
        return dict(outcome='unresolved', reason=res.get('reason','verification failed'))

    # All equivalent JCSA flag representatives, not only the sampler's first square.
    from itertools import chain, islice
    if stratum == 'flagsj':
        cheap = chain.from_iterable(fp.tails(T, stratum, l) for l in realizable_flags(T))
    else:
        cheap = fp.tails(T, stratum, flag)
    if rec.get('_diverse_tails'):
        from collections import defaultdict, deque
        from plan.moves import usi_squares
        buckets=defaultdict(deque)
        for P,mv in islice(cheap,1024):
            path=usi_squares(mv)
            buckets[(path[-1],P[path[0]],len(path),mv.endswith('+'))].append((P,mv))
        ordered=[]
        while buckets:
            for key in list(buckets):
                ordered.append(buckets[key].popleft())
                if not buckets[key]:
                    del buckets[key]
        cheap=iter(ordered)
    seen, choices = set(), []
    if stratum=='flagsj' and rec.get('_targeted_flag_search'):
        from jcsa.flag_predecessors import legal_flag_predecessors
        incoming=((P,mv) for P,mv,_ in legal_flag_predecessors(T,flag,native,cp))
    elif stratum=='term' and rec.get('_targeted_royal_search'):
        incoming=fp.royal_tails(T)
    else:
        incoming=chain(islice(cheap,128),fp.general_tails(T,stratum,raw_budget=20000))
    for P, mv in incoming:
        key = frozenset(P.items()), mv
        if key in seen:
            continue
        seen.add(key)
        # Validate each tail before spending construction effort.
        native.position(to_sfen(P, 'w'))
        if mv not in native.legal() or native.status() != 'playing':
            continue
        native.move(mv)
        board, turn, fl = parse(native.sfen())
        if board != T or turn != 'B' or (stratum == 'flagsj' and fl is None):
            continue
        if cp.mated(P, 'W'):
            trace(dict(event='predecessor_mated', move=mv))
            continue
        choices.append((P,mv))
        if len(choices) >= tail_limit:
            break
    trace(dict(event='tail_choices', count=len(choices), enumerated=len(seen), capped=True))
    if rec.get('_cpp_first'):
        for P,mv in choices[:4]:
            result=cpp_attempt(P,'W',[mv])
            if result is not None:
                return result
    if rec.get('_tail_relax'):
        # These are construction attempts, not exhaustive predecessor proofs.
        # A complete history to P is checked, then the original last move is
        # appended and the whole history to T is independently checked again.
        for i,(P,mv) in enumerate(choices):
            trace(dict(event='tail_relax_start',predecessor=i,move=mv))
            kws=[(s,dict(kw,**options)) for s,kw in
                 [(0,dict(haven=True,shield=True)),(1,dict(haven=True)),
                  (0,dict(strategy='deps',defer=True,park=True,haven=True))]]
            def checkpoint(payload):
                candidate(dict(payload,moves=payload['moves']+[mv],route='tail-relax',turn='B',tail=mv))
            prefix,info=relax_d13(P,cp,eng,turn='W',depth=4,beam=12,tries=6,per_level=2,
                                 full_levels=1,kws=kws,trace=trace,candidate=checkpoint)
            trace(dict(event='tail_relax_result',predecessor=i,info=info))
            if prefix is not None:
                game=prefix+[mv]
                ok,why=verify(game)
                trace(dict(event='independent_verify',predecessor=i,ok=ok,reason=why))
                if ok:
                    return dict(outcome='certified',moves=game,terminal=fp.state_view(native,mate,T,flag=flag)[0],
                                route='tail-relax',predecessor=i,tail=mv,relax_info=info)
    # Round robin across predecessors before trying later strategies on one of them.
    for seed, kw in PRED_STRATEGIES:
        for i,(P,mv) in enumerate(choices):
            started = time.monotonic()
            trace(dict(event='attempt_start', predecessor=i, move=mv, seed=seed, strategy=kw))
            p = MatePlanner(P, eng, cp=cp, seed=seed, end_turn='W', **kw)
            try:
                game = p.run()+[mv]
            except Exception as e:
                trace(dict(event='attempt_failure', predecessor=i, move=mv, seed=seed, strategy=kw,
                           phase=p.phase, plies=len(p.moves), fixes=p.fixes, cache_hits=p.approach_hits, cache_misses=p.approach_misses, placement_repairs=p.placement_repairs, error=repr(e), seconds=time.monotonic()-started))
                continue
            candidate(dict(moves=game,route='tail-cascade',turn='B',seed=seed,strategy=kw,tail=mv))
            ok, why = verify(game)
            trace(dict(event='independent_verify', predecessor=i, ok=ok, reason=why, seconds=time.monotonic()-started))
            if ok:
                return dict(outcome='certified', moves=game, terminal=fp.state_view(native,mate,T,flag=flag)[0], route='tail-cascade', predecessor=i, tail=mv, attempt_seed=seed, strategy=kw)
    return dict(outcome='unresolved', reason='bounded construction exhausted')


def validate_stages(stages):
    if not isinstance(stages,list) or not stages:
        raise ValueError('stages must be a nonempty list')
    for stage in stages:
        seconds=stage.get('seconds')
        options=stage.get('options',{})
        if not isinstance(seconds,(int,float)) or not 0<seconds<float('inf'):
            raise ValueError('each stage needs a finite positive seconds budget')
        if not isinstance(options,dict) or any(not k.startswith('_') or k=='_stages' for k in options):
            raise ValueError('stage options may change construction switches only, never target identity')


def classify_staged(rec, trace, tail_limit, budget):
    """Fixed per-board stages, sharing a total wall budget and original target.

    An interrupted protocol is restarted before a later stage. A timed-out or
    failed attempt has no negative evidential meaning; only an independently
    certified game or a completed existing refutation can finish early.
    """
    stages=rec['_stages'];validate_stages(stages)
    start=time.monotonic()
    result=dict(outcome='unresolved',reason='staged wall-time budget exhausted')
    for i,stage in enumerate(stages):
        remaining=budget-(time.monotonic()-start)
        if remaining<=0:
            break
        allowance=min(remaining,stage['seconds'])
        trace(dict(event='stage_start',stage=i,budget=allowance,options=stage.get('options',{})))
        signal.setitimer(signal.ITIMER_REAL,allowance)
        try:
            result=classify(dict(rec,**stage.get('options',{})),trace,tail_limit)
        except fp.WorkTimeout:
            signal.setitimer(signal.ITIMER_REAL,0)
            trace(dict(event='stage_timeout',stage=i,budget=allowance))
            result=dict(outcome='unresolved',reason='stage wall-time budget exhausted')
            reset()
        except Exception as e:
            signal.setitimer(signal.ITIMER_REAL,0)
            trace(dict(event='stage_exception',stage=i,error=repr(e),traceback=traceback.format_exc()))
            result=dict(outcome='unresolved',reason='stage exception',error=repr(e))
            reset()
        finally:
            signal.setitimer(signal.ITIMER_REAL,0)
        trace(dict(event='stage_result',stage=i,outcome=result['outcome']))
        if result['outcome']!='unresolved':
            return dict(result,stage=i)
    return result


def work(job):
    rec, budget, tail_limit, directory = job
    started = time.monotonic()
    out = {k:rec[k] for k in ('seed','stratum','sfen','development_source')}
    if rec.get('flag'):
        out['flag'] = rec['flag']
    def alarm(*_):
        raise fp.WorkTimeout()
    tracepath = Path(directory)/f"trace-{rec['stratum']}-{rec['seed']}.jsonl"
    profile = None
    if rec.get('_profile'):
        import cProfile
        profile = cProfile.Profile()
    with tracepath.open('x') as f:
        def trace(event):
            if event.get('event')=='candidate_saved_before_verification':
                from jcsa.provisional import save_candidate
                path=save_candidate(Path(directory)/'candidates',rec,event)
                event={k:v for k,v in event.items() if k!='moves'}
                event['candidate_file']=str(path)
            f.write(json.dumps(dict(elapsed=time.monotonic()-started, **event))+'\n')
            f.flush()
        signal.signal(signal.SIGALRM, alarm)
        signal.setitimer(signal.ITIMER_REAL, budget)
        try:
            if profile:
                profile.enable()
            out.update(classify_staged(rec,trace,tail_limit,budget) if rec.get('_stages') else classify(rec, trace, tail_limit))
        except fp.WorkTimeout:
            trace(dict(event='timeout', budget=budget))
            out.update(outcome='unresolved', reason='wall-time budget exhausted')
            reset()
        except Exception as e:
            trace(dict(event='classifier_exception', error=repr(e),traceback=traceback.format_exc()))
            out.update(outcome='unresolved', reason='classifier exception', error=repr(e))
            reset()
        finally:
            if profile:
                profile.disable()
                profile.dump_stats(str(tracepath.with_suffix('.prof')))
            signal.setitimer(signal.ITIMER_REAL, 0)
    if out.get('outcome')=='certified':
        out['canonical_flag']=None if out['terminal'] else out.get('flag')
    out['seconds'] = time.monotonic()-started
    return out


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--targeted-flag-search',action='store_true',help='use untruncated flag-producing enumeration for construction, never a capped refutation')
    ap.add_argument('--targeted-royal-search',action='store_true',help='target last-royal captures, including double captures; construction only')
    ap.add_argument('--complete-flag-refutations',action='store_true',help='exhaust incoming flag moves with dual mate tests before construction; interruptions stay unresolved')
    ap.add_argument('--cpp-first',action='store_true',help='try existing C++ construction, screened and independently replayed under D13b')
    ap.add_argument('--deduplicate-cpp',action='store_true',help='skip identical complete C++ histories before checkpoint/screening; development option')
    ap.add_argument('--batch-native-verification',action='store_true',help='experimental independent reference C++ whole-history verification; default remains Python/native')
    ap.add_argument('--stages',help='fixed JSON stage list; each has seconds and construction options, sharing --budget')
    ap.add_argument('--records',help='saved outcomes; retry unresolved records as development data')
    ap.add_argument('--diverse-tails',action='store_true')
    ap.add_argument('--fresh',type=int,default=0,help='fresh boards per stratum; no tuning during this run')
    ap.add_argument('--sample-seed',type=int,default=2026111603)
    ap.add_argument('--suite',choices=('pilot','historical','all'),default='pilot')
    ap.add_argument('--workers',type=int,default=8)
    ap.add_argument('--budget',type=float,default=120)
    ap.add_argument('--tail-limit',type=int,default=12)
    ap.add_argument('--limit',type=int)
    ap.add_argument('--file-order',choices=('forward','reverse'),default='forward')
    ap.add_argument('--two-ply-first',action='store_true')
    ap.add_argument('--two-ply-witnesses',type=int,default=1)
    ap.add_argument('--tail-relax',action='store_true',help='try backward construction from each retained F/T predecessor before its ordinary cascade')
    ap.add_argument('--preserve-captures',action='store_true')
    ap.add_argument('--relax-cages',action='store_true')
    ap.add_argument('--protect-files',action='store_true')
    ap.add_argument('--repair-placement',action='store_true')
    ap.add_argument('--seeds',help='comma-separated development seeds')
    ap.add_argument('--cache-approach',action='store_true')
    ap.add_argument('--late-royals',action='store_true',help='experimental late placement of the lone Black royal')
    ap.add_argument('--profile',action='store_true',help='cProfile every development board; timings include profiling overhead')
    ap.add_argument('--out',required=True)
    a=ap.parse_args()
    if a.two_ply_witnesses<1 or a.tail_limit<1:
        ap.error('witness and tail limits must be positive')
    stages=json.loads(Path(a.stages).read_text()) if a.stages else None
    if stages is not None:
        validate_stages(stages)
    directory=Path(a.out)
    directory.mkdir(exist_ok=False,parents=True)
    import subprocess
    from plan.cplanner import DEFAULT as planner
    from plan.engine import DEFAULT as engine
    from jcsa.native import NATIVE
    prov=dict(args=vars(a), commit=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
              python=sys.version, files={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in Path('src').rglob('*') if p.suffix in ('.py','.cpp','.h')},
              binaries={p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in (planner,engine,NATIVE)})
    if a.batch_native_verification:
        from jcsa.native_audit import DEFAULT as reference_audit
        prov['binaries'][reference_audit]=hashlib.sha256(Path(reference_audit).read_bytes()).hexdigest()
    (directory/'provenance.json').write_text(json.dumps(prov,indent=2)+'\n')
    if a.fresh:
        fp.init()
        targets=[dict(fp.sample(s,a.sample_seed*1000000+j*100000+i),development_source='fresh-pilot')
                 for j,s in enumerate(('nonterm','flagsj','term')) for i in range(a.fresh)]
        for key in ('cp','eng','native','mate'):
            fp._ctx[key].p.kill()
            fp._ctx[key].p.wait()
        fp._ctx.clear()
    elif a.records:
        targets=[dict(r,development_source='development-retry') for r in map(json.loads,open(a.records)) if r['outcome']=='unresolved'][:a.limit]
    else:
        targets=list(records(a.suite))[:a.limit]
    if a.seeds:
        selected={int(s) for s in a.seeds.split(',')}
        targets=[r for r in targets if r['seed'] in selected]
    import tarfile
    with tarfile.open(directory/'sources.tar.gz','w:gz') as archive:
        for path in Path('src').rglob('*'):
            if path.suffix in ('.py','.cpp','.h'):
                archive.add(path,arcname=str(path))
    for r in targets:
        r['_profile']=a.profile
        r['_cache_approach']=a.cache_approach
        r['_late_royals']=a.late_royals
        r['_repair_placement']=a.repair_placement
        r['_protect_files']=a.protect_files
        r['_relax_cages']=a.relax_cages
        r['_preserve_captures']=a.preserve_captures
        r['_diverse_tails']=a.diverse_tails
        r['_two_ply_first']=a.two_ply_first
        r['_two_ply_witnesses']=a.two_ply_witnesses
        r['_tail_relax']=a.tail_relax
        r['_file_order']=list(reversed(range(12))) if a.file_order=='reverse' else None
        r['_targeted_flag_search']=a.targeted_flag_search
        r['_targeted_royal_search']=a.targeted_royal_search
        r['_complete_flag_refutations']=a.complete_flag_refutations
        r['_cpp_first']=a.cpp_first
        r['_deduplicate_cpp']=a.deduplicate_cpp
        r['_batch_native_verification']=a.batch_native_verification
        if stages is not None:
            r['_stages']=stages
    (directory/'targets.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in targets))
    with Pool(a.workers,initializer=init) as pool, (directory/'outcomes.jsonl').open('x') as f:
        for r in pool.imap_unordered(work,[(r,a.budget,a.tail_limit,str(directory)) for r in targets]):
            f.write(json.dumps(r)+'\n');f.flush()
            print(r['seed'],r['stratum'],r['outcome'],round(r['seconds'],2),flush=True)


if __name__=='__main__':
    main()
