"""Flag-producing retraction, without prefix truncation.

Filters the existing general geometric generator before material combinations:
restore at least one captured lion and exclude a native lion as the prior mover.
A kirin capturing and promoting is included (prior O, resulting N). Full candidate
and native JCSA forward checks follow. No new board-population invariant is used.
Proof use requires the completeness argument and forward/reverse tests in docs.
"""
from count.sampler import to_sfen
from count.sfen import parse
from jcsa import mate_ending as me
from plan.moves import usi_sq
import hashlib
import json


def legal_flag_predecessors(T, flag, native, cp):
    if me._E is None:
        me._init(sampler=False)
    native.position(to_sfen(T,'b',usi_sq(flag)))
    wanted = native.legal()
    seen=set()
    for P,mv in me.predecessors(T,'W',required_capture_role='N',non_lion_capturer=True):
        key=frozenset(P.items()),mv
        if key in seen:
            continue
        seen.add(key)
        if not me._candidate(P,cp):
            continue
        native.position(to_sfen(P,'w'))
        if mv not in native.legal():
            continue
        native.move(mv)
        after,turn,fl=parse(native.sfen())
        if after!=T or turn!='B' or fl is None:
            continue
        # Under D11 all active JCSA flag squares give the same restriction on
        # one board. A disagreement aborts instead of excluding a predecessor
        # that could invalidate an exhaustion proof.
        if native.legal()!=wanted:
            raise ValueError('JCSA flag representatives disagree; cannot certify enumeration completeness')
        yield P,mv,fl


def check_flag_predecessors(T, flag, native, cp, mate, record):
    """Complete F necessary-condition check, or stop at an un-mated witness.

    Every inspected predecessor is recorded with two independent mate tests.
    Exceptions, disagreement and external budget stops propagate to the caller;
    only normal generator exhaustion returns a refutation. A witness alone is
    not a reachability certificate. The transcript uses flag_audit's node format.
    """
    from jcsa.mode import mated
    digest=hashlib.sha256();count=0
    for P,mv,fl in legal_flag_predecessors(T,flag,native,cp):
        cpp=cp.mated(P,'W')
        py=mated(mate,P,'W',None,True,True)
        node=dict(sfen=to_sfen(P,'w'),move=mv,after_flag=fl,cpp_mated=cpp,python_mated=py)
        digest.update((json.dumps(node)+'\n').encode())
        record(node);count+=1
        if cpp!=py:
            raise ValueError('mate implementations disagree in flag predecessor audit')
        if not py:
            return dict(verdict='witness',exhausted=False,legal_predecessors=count,proof_sha256=digest.hexdigest())
    return dict(verdict='refuted',exhausted=True,legal_predecessors=count,proof_sha256=digest.hexdigest())
