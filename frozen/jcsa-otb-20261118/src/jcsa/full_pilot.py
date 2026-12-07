#!/usr/bin/env python3
"""Development classifier for N13/F13/T13; not a registered precision experiment.

Fixed fresh per-board seeds, uniform historical candidate populations. F uses exactly
jcsa_states (the population behind the static mu input), including terminal supersets.
No failure of this bounded construction is a refutation. Save full move lists.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import sys
import time
from multiprocessing import Pool

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
_ctx = {}


def restart_engines():
    from jcsa.native import NativeEngine
    from plan.engine import Engine
    from plan.cplanner import CPlan
    reference=_ctx.pop('reference_audit',None)
    if reference is not None:reference.close()
    _ctx.update(cp=CPlan(), eng=Engine(), native=NativeEngine('jcsa'), mate=NativeEngine('jcsa'))


def init():
    from count.candidates import chu_setup
    from count.sampler import Sampler
    restart_engines()
    for key, kw in [('nonterm', {}), ('term', {'terminal_only': True})]:
        _ctx[key] = Sampler(chu_setup('file', identify_royals=True, **kw), 'file', True)


def sample(stratum, seed):
    from jcsa.flags_jcsa import jcsa_states
    from count.sampler import to_sfen
    rng = random.Random(seed)
    while True:
        T = _ctx['term' if stratum == 'term' else 'nonterm'].sample(rng)[0]
        states = jcsa_states(_ctx['eng'], T) if stratum == 'flagsj' else []
        # Under JCSA k <= 1. Reject zero states; no floating acceptance needed.
        assert len(states) <= 1
        if stratum != 'flagsj' or states:
            return {'stratum': stratum, 'seed': seed, 'sfen': to_sfen(T),
                    'flag': list(states[0][0]) if states else None}


def state_view(native, mate, board, turn='B', flag=None):
    """Rule-relevant view for one fixed board/turn (D3b).

    A terminal bit survives canonical flag removal. A terminal and continuing
    state of the same board are distinct; all terminal flag representatives of
    that board collapse. For continuing states the next-move set identifies the
    one-turn restriction (the flag expires on the next move).
    """
    from count.sampler import to_sfen
    from plan.moves import usi_sq
    from jcsa.mode import mated
    native.position(to_sfen(board, turn.lower(), usi_sq(flag) if flag else '-'))
    terminal = native.status() != 'playing' or mated(mate, board, turn, flag, True, True)
    return terminal, frozenset() if terminal else frozenset(native.legal())


def flag_state_kind(native, mate, board, flag):
    """Classify a nominal F candidate without claiming reachability."""
    actual = state_view(native, mate, board, flag=flag)
    clear = state_view(native, mate, board)
    if actual == clear:
        return 'terminal_duplicate' if actual[0] else 'ineffective'
    return 'induced_terminal' if actual[0] else 'continuing'


def verify(moves, target, stratum, flag, native, mate):
    """Independent native replay: all moves, all prior endings, repetition, target.

    F includes flag-induced terminal states (D3b), distinct from the same
    continuing cleared board. Terminal duplicates belong to N, never F.
    Continuing representatives must remove the same native legal moves.
    N accepts proofs whose final flag is ineffective (including terminal collapse).
    T collapses flags because royals are lost.
    """
    from count.sfen import INITIAL, parse
    from count.sampler import to_sfen
    from jcsa.mode import mated
    native.position(INITIAL)
    seen = set()
    for i, mv in enumerate(moves):
        board, turn, fl = parse(native.sfen())
        key = (frozenset(board.items()), turn, fl)
        if key in seen:
            return False, f'repetition before ply {i}'
        seen.add(key)
        if native.status() != 'playing' or mated(mate, board, turn, fl, True, True):
            return False, f'termination before ply {i}'
        if mv not in native.legal():
            return False, f'illegal at ply {i}'
        native.move(mv)
    board, turn, fl = parse(native.sfen())
    if board != target or turn != 'B':
        return False, 'wrong final board/turn'
    if stratum == 'term':
        return (not any(p == ('B', 'K') for p in board.values()), 'royals-lost target')
    if stratum == 'nonterm':
        if fl is None:
            return True, 'cleared final flag'
        actual = state_view(native, mate, board, flag=fl)
        clear = state_view(native, mate, board)
        same = actual == clear
        why = ('terminal flag collapsed into N' if actual[0] else 'ineffective continuing flag collapsed into N') if same else 'cleared final flag required'
        return same, why
    if fl is None or flag is None:
        return False, 'final flag absent'
    actual = state_view(native, mate, board, flag=fl)
    wanted = state_view(native, mate, board, flag=flag)
    clear = state_view(native, mate, board)
    if wanted == clear:
        return False, 'no additional F state: terminal duplicate or ineffective flag'
    ok = actual == wanted
    return ok, 'flag-induced terminal state' if ok and wanted[0] else 'effective flag equivalence'


def tails(T, stratum, flag):
    """Cheap construction subset, followed by general_tails in the classifier.
    Empty enumeration is NOT an unreachability proof.
    """
    from plan.flags import realizable_flags, terminal_realizations
    from plan.moves import usi
    if stratum == 'term':
        for piece, s, a in terminal_realizations(T):
            P = dict(T)
            del P[s]
            P[a], P[s] = piece, ('B', 'K')
            yield P, usi(a, s, promote=piece != T[s])
    else:
        for piece, a in realizable_flags(T).get(flag, []):
            if flag in T:
                P = dict(T)
                del P[flag]
                P[a], P[flag] = piece, ('B', 'N')
                yield P, usi(a, flag, promote=piece != T[flag])
            else:
                for q, p in T.items():
                    if p != piece or not (q == a or (q[0]-flag[0], q[1]-flag[1]) == (flag[0]-a[0], flag[1]-a[1])):
                        continue
                    P = dict(T)
                    del P[q]
                    P[a], P[flag] = piece, ('B', 'N')
                    yield P, usi(a, q, mid=flag)


def general_tails(T, stratum, raw_budget=5000):
    """Bounded prefix of general capture/promotion/double-move retractions.
    Membership is checked forward in native JCSA. Capping is construction only;
    exhaustion never proves unreachability, including when no tail is yielded.
    """
    from itertools import islice
    from jcsa import mate_ending as me
    from count.sampler import to_sfen
    from count.sfen import parse
    if me._E is None:
        me._init(sampler=False)
    for P, mv in islice(me.predecessors(T, 'W'), raw_budget):
        if not any(p == ('B', 'K') for p in P.values()) or not me._candidate(P, _ctx['cp']):
            continue
        native = _ctx['native']
        native.position(to_sfen(P, 'w'))
        if mv not in native.legal():
            continue
        native.move(mv)
        after, turn, flag = parse(native.sfen())
        if after == T and turn == 'B' and (stratum != 'flagsj' or flag is not None):
            yield P, mv


def royal_tails(T):
    """Target royal captures directly, including two-royal double captures.

    No raw-prefix truncation; callers may cap the retained construction choices.
    No exhaustion-based refutation is exposed by this construction helper.
    """
    from jcsa import mate_ending as me
    from count.sampler import to_sfen
    from count.sfen import parse
    if any(p == ('B','K') for p in T.values()):
        raise ValueError('royal-capture target must have no Black royal')
    if me._E is None:
        me._init(sampler=False)
    seen=set()
    for P,mv in me.predecessors(T,'W',required_capture_role='K'):
        key=frozenset(P.items()),mv
        if key in seen:
            continue
        seen.add(key)
        if not me._candidate(P,_ctx['cp']):
            continue
        native=_ctx['native']
        native.position(to_sfen(P,'w'))
        if mv not in native.legal():
            continue
        native.move(mv)
        after,turn,_=parse(native.sfen())
        if after==T and turn=='B':
            yield P,mv


def _work(job):
    from count.sfen import parse
    from plan.lanes import lane_ok
    from plan.mateplan import MatePlanner, plan_d13, PlannerError, Repetition
    stratum, seed, attempts, budget = job
    start = time.monotonic()
    rec = sample(stratum, seed)
    T = parse(rec['sfen'])[0]
    flag = tuple(rec['flag']) if rec['flag'] else None
    rec.update(outcome='unresolved', reason='construction budget exhausted', attempts=0)
    if not lane_ok(T):
        rec.update(outcome='unreachable', reason='I10')
    elif stratum == 'nonterm':
        res = plan_d13(T, _ctx['cp'], _ctx['eng'], pipeline='v2')
        if res['ok']:
            ok, why = verify(res['moves'], T, stratum, flag, _ctx['native'], _ctx['mate'])
            rec.update(reason=why)
            if ok:
                rec.update(outcome='certified', moves=res['moves'], terminal=state_view(_ctx['native'], _ctx['mate'], T)[0])
        else:
            from jcsa import mate_ending as me
            if me._E is None:
                me._init(sampler=False)
            r1 = me.retract(T, _ctx['cp'])
            rec['retract'] = r1
            if r1[0] == 'unreachable':
                rec.update(outcome='unreachable', reason='complete one-ply mate refutation')
            elif r1[0] == 'reachable':
                r2 = me.retract2(T, _ctx['cp'], max_q=200000)
                rec['retract2_kind'] = r2[0]
                if r2[0] == 'unreachable':
                    rec.update(outcome='unreachable', reason='complete two-ply mate refutation', retract2=r2)
    else:
        from itertools import chain, islice
        seen = set()
        candidates = chain(islice(tails(T, stratum, flag), 2), general_tails(T, stratum))
        for P, mv in candidates:
            key = frozenset(P.items()), mv
            if key in seen:
                continue
            seen.add(key)
            if rec['attempts'] >= attempts:
                break
            rec['attempts'] += 1
            if _ctx['cp'].mated(P, 'W'):
                continue
            try:
                p = MatePlanner(P, _ctx['eng'], cp=_ctx['cp'], seed=0, end_turn='W')
                moves = p.run() + [mv]
            except (PlannerError, Repetition) as e:
                rec['reason'] = str(e)
                continue
            ok, why = verify(moves, T, stratum, flag, _ctx['native'], _ctx['mate'])
            rec['reason'] = why
            if ok:
                rec.update(outcome='certified', moves=moves, terminal=state_view(_ctx['native'], _ctx['mate'], T, flag=flag)[0])
                break
    if rec['outcome']=='certified':
        rec['canonical_flag']=None if rec['terminal'] else rec.get('flag')
    rec['seconds'] = time.monotonic() - start
    return rec


class WorkTimeout(BaseException):
    pass


def work(job):
    import signal
    start = time.monotonic()
    def alarm(*_):
        raise WorkTimeout()
    signal.signal(signal.SIGALRM, alarm)
    signal.setitimer(signal.ITIMER_REAL, job[3])
    try:
        return _work(job)
    except WorkTimeout:
        # Preserve the exact draw independently of where the construction stopped.
        # Sampling is deterministic; restart engine processes because protocol state
        # may be interrupted. Re-drawing does not replace or omit this sample.
        signal.setitimer(signal.ITIMER_REAL, 0)
        for key in ('cp', 'eng', 'native', 'mate'):
            proc = _ctx[key].p
            proc.kill()
            proc.wait()
        from jcsa import mate_ending as me
        if me._E is not None:
            me._E.p.kill()
            me._E.p.wait()
            me._E = None
        restart_engines()
        rec = sample(job[0], job[1])
        rec.update(outcome='unresolved', reason='wall-time budget exhausted',
                   seconds=time.monotonic()-start, budget_seconds=job[3])
        return rec
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--n', type=int, default=2, help='boards per stratum (development smoke only)')
    ap.add_argument('--seed', type=int, default=2026111601)
    ap.add_argument('--workers', type=int, default=8)
    ap.add_argument('--budget-seconds', type=float, default=120)
    ap.add_argument('--attempts', type=int, default=4)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    path = Path(a.out)
    # Exclusive creation protects prior evidence. Record source and binary identities.
    import subprocess
    from plan.cplanner import DEFAULT as planner
    from plan.engine import DEFAULT as engine
    from jcsa.native import NATIVE
    provenance = {'args': vars(a), 'commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
                  'source_files': {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
                                   for p in sorted(Path('src').rglob('*')) if p.suffix in ('.py', '.cpp', '.h')},
                  'files': {str(p): hashlib.sha256(Path(p).read_bytes()).hexdigest()
                            for p in [__file__, planner, engine, NATIVE]}, 'python': sys.version,
                  'environment': {k: v for k, v in os.environ.items() if k.startswith('CHU_')}}
    jobs = [(s, a.seed * 1000000 + j * 100000 + i, a.attempts, a.budget_seconds)
            for j, s in enumerate(('nonterm', 'flagsj', 'term')) for i in range(a.n)]
    with path.open('x') as fh:
        path.with_suffix('.provenance.json').write_text(json.dumps(provenance, indent=2)+'\n')
        with Pool(a.workers, initializer=init, maxtasksperchild=20) as pool:
            for rec in pool.imap_unordered(work, jobs):
                fh.write(json.dumps(rec)+'\n')
                fh.flush()
                print(rec['stratum'], rec['seed'], rec['outcome'], round(rec['seconds'], 2), flush=True)


if __name__ == '__main__':
    main()
