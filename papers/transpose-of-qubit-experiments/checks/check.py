"""Exact primal and dual certificates; run with python3 verify.py."""
from fractions import Fraction as Q
from itertools import product
from math import prod

J = (1,-1,1)
rotations = [s for s in product((-1,1), repeat=3) if prod(s)==1]
flips = [tuple(int(a!=b) for a,b in zip(s,J)) for s in rotations]
assert sorted(map(sum,flips)) == [1,1,1,3]
def certify(r):
    if 0 in r:
        i = r.index(0)
        assert any(f[i] and sum(f)==1 for f in flips)
        return Q(0)
    t = 1/sum(1/a for a in r)
    weights = [t/r[f.index(1)] if sum(f)==1 else Q(0) for f in flips]
    assert sum(weights)==1 and min(weights)>=0
    dual = [t/a for a in r]
    for i in range(3):
        assert r[i]*sum(w*f[i] for w,f in zip(weights,flips))==t
    for f in flips:
        assert sum(d*a*b for d,a,b in zip(dual,r,f))>=t
    return t
grid = [Q(0), Q(1,1000), Q(1,4), Q(1,2), Q(1)]
for r in product(grid,repeat=3):
    certify(r)
assert certify((Q(1),Q(1,2),Q(1,4)))==Q(1,7)
assert certify((Q(1),)*3)==Q(1,3)
print("PASS: 125 rational radius triples; four channel vertices; weighted primal and dual bounds.")
