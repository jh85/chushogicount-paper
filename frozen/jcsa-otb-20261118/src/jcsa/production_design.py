"""Conditional multi-size design; creates identifiers/alpha budgets, never samples.

The scientific and resource gate is assessed after completed fresh validation.
No execution or automatic production authorization is implemented here.
"""
from fractions import Fraction
import re

N_LOOKS=(100000,250000,500000,1000000,2000000)
F_SIZE=40000
T_SIZE=24000
ALPHA=Fraction(27,10000)
SHARED_TAIL=Fraction(1,4000)   # both tails for static mu, F and T, reused at all looks
N_TAIL=Fraction(3,25000)       # both N tails at each of five predetermined sizes


def seed_id(domain,stratum,index):
    if not re.fullmatch(r'[A-Za-z0-9_-]+',domain):raise ValueError('invalid seed domain')
    if stratum not in ('nonterm','flagsj','term') or not isinstance(index,int) or index<0:
        raise ValueError('invalid sample identity')
    # Length prefix keeps the encoding injective across domains/strata/indices.
    # Python Random's version-2 string seeding is recorded with the Python build.
    return f'{len(domain)}-{domain}-{stratum}-{index}'


def plan():
    spent=6*SHARED_TAIL+2*len(N_LOOKS)*N_TAIL
    assert spent==ALPHA
    encode=lambda f:dict(numerator=f.numerator,denominator=f.denominator)
    return dict(status='conditional; not a production launch',n_looks=list(N_LOOKS),flag_size=F_SIZE,terminal_size=T_SIZE,
                joint_alpha=encode(ALPHA),shared_one_sided_alpha=encode(SHARED_TAIL),n_one_sided_alpha_per_look=encode(N_TAIL),
                total_spent_alpha=encode(spent),seed_scheme='length-prefixed domain-stratum-index UTF-8 string, Python Random version 2',
                proof_effort='adaptive sound classification at each fixed size; unclassified pool members stay unresolved',
                stopping='both model-widened endpoints round identically to three significant digits; otherwise next declared size',
                production_started=False)


if __name__=='__main__':
    import json
    print(json.dumps(plan(),indent=2))
