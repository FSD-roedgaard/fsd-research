"""Conditional four-set moments and polynomial certificates on four symbols."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from profile_tools import profiles
from four_symbol import four_score

@lru_cache(None)
def comps(k,q):
    return [(k,)] if q==1 else [(i,)+tail for i in range(k+1) for tail in comps(k-i,q-1)]

def shapes(k,d):
    return [a for a in comps(k,4) if tuple(sorted(a[:d],reverse=True)+sorted(a[d:],reverse=True))==a]

def b(c,a):
    return prod(comb(x,y) for x,y in zip(c,a))

@lru_cache(None)
def conditional(n,r):
    m,d=divmod(n,4)
    M=tuple(m+(i<d) for i in range(4))
    coef=[]
    for a in comps(r,4):
        leftover=tuple(v-u for u,v in zip(a,M))
        if min(leftover)<0:coef.append(0);continue
        coef.append(sum((max(u+v for u,v in zip(a,j))-2)*b(leftover,j) for j in comps(4-r,4)))
    base=coef[-1]
    return ([c-base for c in coef],base)

@lru_cache(None)
def bins(p,r):
    return [b(p,a) for a in comps(r,4)]

@lru_cache(None)
def basis_rows(k,n):
    m,d=divmod(n,4);M=tuple(m+(i<d) for i in range(4))
    H=2-3*four_score(M)
    rs=(2,4)
    cs={r:conditional(n,r) for r in rs}
    def row(p):
        return (1,)+((sum(p[:d]),) if d else ())+tuple(sum(a*b for a,b in zip(bins(p,r),cs[r][0])) for r in rs)
    b0=(F(1),)+((F(k*d*(m+1),n),) if d else ())+tuple(comb(k,r)*(comb(n-r,4-r)*H-cs[r][1]) for r in rs)
    return row,b0

def finite_diffs(seq):
    while seq:
        yield seq[0]
        seq=[b-a for a,b in zip(seq,seq[1:])]

def dense(k,n):
    m,d=divmod(n,4); M=tuple(m+(i<d) for i in range(4))
    return F(sum((k-max(a))*b(M,a) for a in comps(k,4)),(k-1)*comb(n,k))

def active():
    for d in range(4):
        for k in range(2,23):
            def gap(m):
                n=4*m+d
                return (dense(k,n)-four_score(tuple(m+(i<d) for i in range(4))))*(k-1)*comb(n,k)*3*comb(n,4)
            for m in range(1,8):
                if 4*m+d>=max(7,k):
                    assert gap(m)>=0,(m,d,k)
            assert min(finite_diffs([gap(m) for m in range(8,8+k+5)]))>=0,(d,k)
    for n in (5,6):
        assert [k for k in range(2,n+1) if dense(k,n)==min(dense(j,n) for j in range(2,n+1))]==[5]
        assert dense(5,n)==F(3,4)
    print('Dense q=4: active order 4 for all n>=7; sizes 5 and 6 active at 5.')
if __name__=='__main__':active()
