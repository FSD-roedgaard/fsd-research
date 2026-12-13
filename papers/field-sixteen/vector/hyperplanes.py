"""Exact upper-space test for one hyperplane section of F_16 multiplication.

Usage: python3 -B hyperplanes.py six.txt
CPython 3.10+. Truth tables are packed in integers. No external packages needed.
"""
import sys
import itertools
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def mul(a,b):
    out=0
    while a:
        if a&1: out^=b
        a>>=1
        b<<=1
        if b&16: b^=19
    return out


def span(rows):
    s=[0]
    for a in rows:
        s+=[a^b for b in s]
    return s


def reduce(v,basis):
    for a in basis:
        v=min(v,v^a)
    return v


def canonical(rows):
    # Reduced echelon basis with the most significant bit the first pivot.
    piv=[]
    for a in rows:
        v=reduce(a,piv)
        if v:piv=sorted(piv+[v],reverse=True)
    out=[]
    for a in reversed(piv):
        out.insert(0,reduce(a,out))
    return tuple(out)


def meet(A,B):
    # Reduce B mod A. Track the elements of A used during elimination.
    rows=[(a,a) for a in A]
    answer=[]
    for b in B:
        x,v=b,0
        for r,w in rows:
            if x>(x^r):x^=r;v^=w
        if x:
            rows.append((x,v))
            rows.sort(reverse=True)
        else:answer.append(v)
    ans=canonical(answer)
    assert len(ans)==len(A)+len(B)-len(canonical(A+B))
    assert all(not reduce(t,A) and not reduce(t,B) for t in ans)
    return ans


def pack(values,n):
    return tuple(sum(((v>>k)&1)<<i for i,v in enumerate(values)) for k in range(n))


def inputs(n):
    return pack(range(1<<n),n)


def affine(n):
    return canonical(inputs(n)+((1<<(1<<n))-1,))


def target(n):
    # Both the six-variable and seven-variable products use x in {0,...,7}.
    return canonical(affine(n)+pack([mul(i%8,i//8) for i in range(1<<n)],4))


def restrict(row,indices):
    return sum(((row>>j)&1)<<i for i,j in enumerate(indices))


def lift(row,indices):
    return sum(((row>>i)&1)<<j for i,j in enumerate(indices))


def panels(n):
    a=span(inputs(n))
    f=affine(n)
    out={reduce(a[i]&a[j],f) for i,j in itertools.combinations(range(1,1<<n),2)}
    assert len(out)==((1<<n)-1)*((1<<n)-2)//6
    return out


def read_six(path):
    f=affine(6)
    target6=target(6)
    assert len(target6)==11
    raw6=panels(6)
    pure_x={reduce(a&b,f) for a,b in itertools.combinations(span(inputs(6)[:3])[1:],2)}
    assert len(pure_x)==7
    families=set()
    summary={}
    accepted=0
    for line in Path(path).read_text().splitlines():
        parts=line.split()
        if parts[0]=='summary':
            summary[parts[1]]=tuple(map(int,parts[2:]))
            continue
        assert len(parts)==3 and parts[0]=='W'
        p,h=map(int,parts[1:])
        assert reduce(p,f) in raw6
        V=canonical(target6+(p,h))
        assert len(V)==13
        assert all(reduce(t,V) for t in pure_x)
        assert canonical(f+tuple(a for a in raw6 if not reduce(a,V)))==V
        families.add(V)
        accepted+=1
    assert summary=={'A':(651,9,2547595,106874,115),
                    'B':(1,7,1835,495,0),'C':(1,7,2075,95,0)}
    assert accepted==115 and len(families)==19
    return sorted(families)


def check_field():
    F=set(range(16))
    for s in range(1,16):
        assert {mul(x,s) for x in F}==F
    # Every binary hyperplane is a multiple of H. All binary 2-planes occur
    # among the scaled Frobenius images of the two displayed representatives.
    hyper={tuple(sorted(mul(a,b) for b in range(8))) for a in range(1,16)}
    assert len(hyper)==15
    orbits=[]
    for z in (2,6):
        orbit=set()
        for _ in range(4):
            for a in range(1,16):
                orbit.add(tuple(sorted(mul(a,b) for b in (0,1,z,1^z))))
            z=mul(z,z)
        orbits.append(orbit)
    assert sorted(map(len,orbits))==[5,30] and not orbits[0]&orbits[1]
    subplanes={tuple(sorted((0,a,b,a^b))) for a,b in itertools.combinations(range(1,16),2)}
    assert orbits[0]|orbits[1]==subplanes
    # Three field products over F_4 suffice for F_16. Cost three AND each.
    # F_4={0,1,w,1+w}, w=6, w^2=w+1. Use explicit binary coordinates.
    def kar(a,b):
        u,v=(a&1,a>>2)
        r,s=(b&1,b>>2)
        L=u&r
        M=v&s
        N=(u^v)&(r^s)
        return L^M^mul(6,N^L)
    K=(0,1,6,7)
    assert all(kar(a,b)==mul(a,b) for a,b in itertools.product(K,repeat=2))
    Z=2
    for a,b,c,d in itertools.product(K,repeat=4):
        L,M,N=kar(a,c),kar(b,d),kar(a^b,c^d)
        assert mul(a^mul(Z,b),c^mul(Z,d))==L^mul(Z,N^L^M)^mul(mul(Z,Z),M)


def section_maps(h):
    # q7 input i=x+8*y. For h with nonzero y part, the two slices are
    # parametrized by (x,s) in H^2 via y=c*x+d*s+offset.
    assert 8<=h<128
    def parity(i):return (i&h).bit_count()&1
    d=next(k for k in range(1,16) if all(not parity(mul(k,t)<<3) for t in range(8)))
    c=next(k for k in range(16) if all(not parity(t^(mul(k,t)<<3)) for t in range(8)))
    zero=tuple((i%8)|((mul(c,i%8)^mul(d,i//8))<<3) for i in range(64))
    one=tuple(i^(h&-h) for i in zero)
    for mode,I in enumerate((zero,one)):
        assert len(set(I))==64 and all(parity(i)==mode for i in I)
        assert canonical([restrict(v,I) for v in target(7)])==target(6)
    return (zero,one)


def compatible(family,g):
    masks=[64,g]
    if (g^64)>=8:masks.append(g^64)
    slices=[I for h in masks for I in section_maps(h)]
    candidates=range(len(family))
    # Each pair of slices in distinct directions has a common set of 32
    # records. Compare the full image spaces there, including constants.
    matches={}
    for i,I in enumerate(slices):
        for j,J in enumerate(slices[:i]):
            if i//2==j//2:continue
            common=sorted(set(I)&set(J))
            assert len(common)==32
            P=[I.index(x) for x in common]
            Q=[J.index(x) for x in common]
            R=[canonical([restrict(v,P) for v in W]) for W in family]
            S=[canonical([restrict(v,Q) for v in W]) for W in family]
            for u in candidates:
                matches[j,i,u]={v for v in candidates if S[u]==R[v]}
    def assignments(prev):
        i=len(prev)
        if i==len(slices):
            yield prev
            return
        possible=set(candidates)
        for j,u in enumerate(prev):
            if (j,i,u) in matches:possible&=matches[j,i,u]
        for k in sorted(possible):yield from assignments(prev+[k])
    for js in assignments([]):
        ext=[tuple(lift(a,I) for a in family[k]) for I,k in zip(slices,js)]
        E=canonical(ext[0]+ext[1])
        for i in range(2,len(ext),2):
            E=meet(E,canonical(ext[i]+ext[i+1]))
        yield E


def check():
    check_field()
    family=read_six(sys.argv[1])
    print('PASS six-bit transfer, distinct type-A spaces',len(family))
    products=panels(7)
    all_q=canonical(affine(7)+tuple(a&b for a,b in itertools.combinations(inputs(7),2)))
    assert len(all_q)==29 and len(products)==2667
    linear=span(inputs(7))
    counts=Counter()
    assigned=Counter()
    tested=0
    for g in range(8,128):
        if g==64:continue
        need=canonical(target(7)+(linear[64]&linear[g],))
        assert len(need)==13
        for E in compatible(family,g):
            assigned[len(E)]+=1
            if len(E)<15:continue
            assert all(not reduce(x,E) for x in need)
            assert all(not reduce(x,all_q) for x in E)
            remaining=canonical([reduce(x,need) for x in E])
            assert len(remaining) in (2,3)
            prod_in_E=[x for x in products if not reduce(x,E)]
            generated=canonical(affine(7)+tuple(prod_in_E))
            counts[len(E),len(generated)]+=1
            lifts={canonical(need+(x,y)) for x,y in itertools.combinations(span(remaining)[1:],2)}
            assert len(lifts)==(1 if len(remaining)==2 else 7)
            for W in lifts:
                assert len(W)==15
                D=canonical(affine(7)+tuple(x for x in prod_in_E if not reduce(x,W)))
                assert len(D)<15
                tested+=1
    print('Seven-bit second directions tested',119)
    print('Dimensions of compatible upper spaces',sorted(assigned.items()))
    print('Upper dimension and span of contained products, including affine',sorted(counts.items()))
    assert counts=={(15,12):288,(15,11):2,(16,16):60,(16,14):32,(16,15):8}
    assert tested==990
    print('PASS candidate 15-dimensional spaces tested',tested)
    print('PASS unrestricted cost for H times F16 is 8 and for F16 times F16 is 9')


if __name__=='__main__':check()
