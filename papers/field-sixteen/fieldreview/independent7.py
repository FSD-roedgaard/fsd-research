#!/usr/bin/env python3
"""Recompute the seven-bit obstruction via direct truth-space annihilators."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions are mandatory")

# Binary field F16 over polynomial X^4+X+1.
powers = [1, 2, 4, 8, 3, 6, 12, 11, 5, 10, 7, 14, 15, 13, 9]
for i,x in enumerate(powers):
    assert powers[(i+1)%15] == (2*x ^ (0x13 if x >= 8 else 0))
assert set(powers) == set(range(1,16))

def mul(x,y):
    return powers[(powers.index(x)+powers.index(y))%15] if x and y else 0

def dot(a,b):
    return (a & b).bit_count() & 1

def check_changes():
    # Every nonzero linear functional is topbit(a X) for unique nonzero a.
    assert len({tuple(mul(x,a)>>3 for x in range(16)) for a in range(1,16)}) == 15
    # All 35 binary two-spaces are accounted for, including those outside H.
    planes = {frozenset((0,a,b,a^b)) for a,b in combinations(range(1,16),2)}
    assert len(planes)==35
    orbits=[]
    for b in (2,6):
        B = {0,1,b,1^b}
        orbit = set()
        for _ in range(4):
            for d in range(1,16):
                orbit.add(frozenset(mul(d,x) for x in B))
            B = {mul(x,x) for x in B}
        orbits.append(orbit)
    assert (orbits[0] | orbits[1]) == planes and not (orbits[0] & orbits[1])
    print("two-space orbit sizes", *(len(o) for o in orbits))

def basis(rows):
    heads={}
    for x in rows:
        while x:
            p=x.bit_length()-1
            if p not in heads:
                heads[p]=x
                break
            x ^= heads[p]
    for p in sorted(heads):
        for j in heads:
            if j>p and heads[j]>>p&1:
                heads[j] ^= heads[p]
    return tuple(heads[i] for i in sorted(heads,reverse=True))

def rest(x,B):
    for r in B:
        x=min(x,x^r)
    return x

def perp(B,n):
    heads={r.bit_length()-1:r for r in B}
    return tuple((1<<j) | sum(1<<p for p in heads if heads[p]>>j&1)
                 for j in range(n) if j not in heads)

def span(B):
    vals=[0]
    for r in B:
        vals += [x^r for x in vals]
    return vals

def tt(n,f):
    return sum(f(i)<<i for i in range(1<<n))

def affine(n):
    return basis([(1<<(1<<n))-1]+[tt(n,lambda i:i>>k&1) for k in range(n)])

def q_outputs(n):
    return [tt(n,lambda i:mul(i&7,i>>3)>>k&1) for k in range(4)]

def scatter(w,points):
    v=0
    while w:
        k=w&(-w)
        v |= 1<<points[k.bit_length()-1]
        w ^= k
    return v

def pull(w,points):
    return sum(((w>>p)&1)<<i for i,p in enumerate(points))

A6=affine(6)
A7=affine(7)
B6=basis((*A6,*q_outputs(6)))
B7=basis((*A7,*q_outputs(7)))
assert (len(B6),len(B7))==(11,12)

fname=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("independent6.txt")
cats=[basis((*A6,*map(int,line.split()[1:]))) for line in fname.read_text().splitlines()
      if line.startswith("space ")]
assert len(cats)==len(set(cats))==19
for U in cats:
    assert len(U)==13 and basis((*U,*B6))==U
    assert all(not dot(a,b) for a in U for b in perp(U,64))
duals=[perp(U,64) for U in cats]

@lru_cache(None)
def slice_catalog(h,bit):
    # Embed H x H in H x F as (x,y)->(x, c*x + d*y + t).
    u=h&7
    v=h>>3
    c=next(i for i in range(16) if all(dot(v,mul(i,x))==dot(u,x) for x in range(8)))
    d=next(i for i in range(1,16) if all(dot(v,mul(i,y))==0 for y in range(8)))
    t=next(i for i in range(16) if dot(v,i)==bit)
    points=[(x | ((mul(c,x)^mul(d,y)^t)<<3)) for y in range(8) for x in range(8)]
    assert len(set(points))==64 and all(dot(h,i)==bit for i in points)
    assert basis(pull(w,points) for w in A7)==A6
    assert basis(pull(w,points) for w in B7)==B6
    mask=sum(1<<i for i in points)
    projections=[tuple(scatter(w,points) for w in U) for U in cats]
    constraints=[tuple(scatter(w,points) for w in D) for D in duals]
    return mask,projections,constraints

def assignments(slices):
    # Pairwise compatibility by equality of the two pointwise restrictions.
    matches={}
    n=len(slices)
    for i,j in combinations(range(n),2):
        mask=slices[i][0] & slices[j][0]
        assert mask.bit_count() in (0,32)
        def signatures(t):
            return [basis(v & mask for v in V) for V in slices[t][1]]
        s,t=signatures(i),signatures(j)
        matches[i,j]=[sum(1<<b for b,u in enumerate(t) if u==r) for r in s]
    def rec(prefix):
        j=len(prefix)
        if j==n:
            yield prefix
            return
        allowed=(1<<len(cats))-1
        for i,val in enumerate(prefix):
            allowed &= matches[i,j][val]
        while allowed:
            b=allowed&-allowed
            yield from rec(prefix+[b.bit_length()-1])
            allowed ^= b
    yield from rec([])

# Direct enumeration of all linear-factor products, independent of any
# degree or rank classification of alternating forms.
lines=[tt(7,lambda i:dot(i,h)) for h in range(128)]
planes={rest(a&b,A7) for a,b in combinations(lines[1:],2)}
assert len(planes)==2667
deg2=basis((*A7,*planes))
assert len(deg2)==29
assert all(abs(128-2*x.bit_count()) in (0,64) for x in planes)
def hyperplanes(V,R):
    # Enumerate every W of dimension 15 with V <= W <= R.
    if len(R)==15:
        yield R
        return
    assert len(R)==16
    complement=span(basis(rest(w,V) for w in R))
    assert len(complement)==8
    for t in range(1,8):
        W=basis((*V,*(r for i,r in enumerate(complement) if not dot(i,t))))
        assert len(W)==15
        yield W

def check7():
    approx=Counter()
    survive=Counter()
    ranks=Counter()
    count=0
    weights=Counter()
    for g in range(8,128):
        if g==64:
            continue
        count+=1
        normals=[64,g]+([64^g] if (64^g)>=8 else [])
        slices=[slice_catalog(h,b) for h in normals for b in (0,1)]
        V=basis((*B7, lines[64]&lines[g]))
        assert len(V)==13
        for choice in assignments(slices):
            constraints=basis(e for i,j in enumerate(choice) for e in slices[i][2][j])
            dim=128-len(constraints)
            approx[dim]+=1
            if dim<15:
                continue
            R=basis(perp(constraints,128))
            assert len(R)==dim
            assert basis((*R,*V))==R
            assert all(not rest(w,deg2) for w in R)
            # Alternative finite proof, dispensing with the classification of
            # minimum-weight quadratics. Every nonconstant novel product gives
            # four disjoint nonempty indicators. Check the minimum weight and
            # recover all possible products by direct enumeration.
            values=span(R)[1:]
            assert min(v.bit_count() for v in values)==32
            small={rest(v,A7) for v in values if v.bit_count()==32}
            weights.update({dim:len(values)})
            # Check that every projection of R lies in the selected catalog space.
            for k,(mask,rows,_) in enumerate(slices):
                D=basis(rows[choice[k]])
                assert all(not rest(w&mask,D) for w in R)
            rank_two=[q for q in span(basis(rest(w,A7) for w in R)) if q in planes]
            assert set(rank_two)==small
            D=basis((*A7,*rank_two))
            survive[dim,len(D),len(basis((*D,*B7)))]+=1
            candidates=list(hyperplanes(V,R))
            assert len(set(candidates))==len(candidates)==(1 if dim==15 else 7)
            for W in candidates:
                assert basis((*W,*V))==W and basis((*W,*R))==R
                generated=basis((*A7,*(p for p in rank_two if not rest(p,W))))
                assert len(generated)<15
                ranks[dim,len(generated)]+=1
    assert count==119
    print("normals tested",count)
    print("agreement assignments by dimension",sorted(approx.items()))
    print("survivors by (dimension, generated rank, generated with targets)",sorted(survive.items()))
    print("15-subspaces by (parent dimension, generated rank)",sorted(ranks.items()))
    print("nonzero truth tables scanned, multiplicities included",sorted(weights.items()))
    print("survivors",sum(survive.values()),"tested 15-subspaces",sum(ranks.values()))
    assert sum(survive.values())==390 and sum(ranks.values())==990
    print("PASS")

if __name__=="__main__":
    check_changes()
    check7()

