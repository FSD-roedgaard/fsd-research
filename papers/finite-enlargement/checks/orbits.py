"""Independent weight enumeration and integer congruence, using a difference basis.
Python 3.10+. No inputs or external modules. Exit by exception on failure.
"""
from collections import Counter,defaultdict
from itertools import product,combinations_with_replacement,permutations
from fractions import Fraction
if not __debug__: raise RuntimeError("assertions required")
letters=range(4)
def basis():
    for t in combinations_with_replacement(letters,3):
        groups=defaultdict(list)
        for w in sorted(set(permutations(t))):groups[w[2]].append(w)
        if len(groups)<2:continue
        a,*rest=groups.values()
        for b in rest:
            yield {**{w:len(b) for w in a},**{w:-len(a) for w in b}}
def bell(col,l):
    v=Counter()
    for w,x in col.items():
        for r in range(3):
            if w[r]!=w[l]:continue
            for c in letters:
                z=list(w); z[r]=z[l]=c
                v[tuple(z)]+=x
    return v
def residual(v):
    r=Counter({w:52*x for w,x in v.items()})
    for l in range(3,7):
        y=bell(v,l)
        r.subtract({w:8*x for w,x in y.items()})
        r.update(bell(y,l))
    return r
def inertia(A):
    # Integer congruence with primitive row cancellation, no reused pivots.
    from math import gcd
    null=0
    while A:
        d=A[-1][-1]
        assert d>=0
        last=A.pop()
        if not d:
            assert not any(last)
            for a in A: assert a.pop()==0
            null+=1
            continue
        # Symmetric Schur complement, scaled by a common positive number.
        C=[[d*v-a[-1]*b for v,b in zip(a[:-1],last)] for a in A]
        scale=max(1,gcd(*(gcd(*row) for row in C)))
        A=[[e//scale for e in row] for row in C]
    return null
blocks=defaultdict(list)
for u in basis():
    t=next(iter(u))
    for v in product(letters,repeat=4):
        w=tuple(t.count(i)-v.count(i) for i in letters)
        blocks[w].append({x+v:a for x,a in u.items()})
assert sum(map(len,blocks.values()))==5120
null=total=0
for w,B in sorted(blocks.items()):
    if tuple(sorted(w))!=w:continue
    copies=set(permutations(w))
    assert all(len(blocks[t])==len(B) for t in copies)
    C=[residual(v) for v in B]
    A=[[sum(a*h[x] for x,a in v.items()) for v in B] for h in C]
    assert all(list(b)==a for a,b in zip(A,zip(*A)))
    z=inertia(A)
    print(w,len(B),len(copies),z)
    total+=len(B)*len(copies); null+=z*len(copies)
assert (total,null)==(5120,12)
assert 1-Fraction(52,60)==(1-Fraction(3,4))*Fraction(8,15)==Fraction(2,15)
print('PASS',total,'dimensions, nullity',null,'gap 2/15')
