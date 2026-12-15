"""Exact lower bound for a repeated-column code witness.
Standard library, no floating point. See the finite certificate in main.tex for the derivation.
"""
from math import factorial,prod,comb,isqrt
from itertools import combinations_with_replacement as cwr, permutations
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
if not __debug__: raise SystemExit("Run with assertions enabled.")
S=1<<64
def scaled(z,upper=False):
    y=z*S
    return -((-y)//1) if upper else y//1
def power(x,e,upper=False):
    """x integer in units 1/S, e nonnegative rational, output in units 1/S."""
    assert x>0 and e>=0
    k=scaled(e,upper=(upper==(x>=S)))
    if upper:
        div=lambda v:(v+S-1)//S
        root=lambda v:1+isqrt(v*S-1)
    else:
        div=lambda v:v//S
        root=lambda v:isqrt(v*S)
    part=k//S
    ans=S
    for _ in range(part): ans=div(ans*x)
    for i in reversed(range(64)):
        x=root(x)
        if k>>i&1: ans=div(ans*x)
    return ans
def reps(first):
    # Relabelings of complements of Fano lines, respecting block parity.
    base=[[j for j in range(1,8) if (j&v).bit_count()%2] for v in range(1,8)]
    H=set()
    for a in permutations(range(first)):
        for b in permutations(range(first,7)):
            h=a+b
            B=tuple(sorted(tuple(sorted(h[j-1] for j in L)) for L in base))
            H.add(B)
    assert len(H)==(6 if first==3 else 30)
    return sorted(H)
def classes(k,odd,M):
    for U in cwr(range(odd,M+1,2),k):
        yield U,factorial(k)//prod(factorial(n) for n in Counter(U).values())
def certify():
    r=F(42729736,10**8)
    p=(1-r)/(3*r)
    q=7*(1-r)/3
    t=F(177,10000)
    m=218
    M=14
    A=1+7*t**4
    B=t**3*(7+t**4)
    c=(1-t**4)/A
    d=(t**4-1)/(7+t**4)
    # Lower binomial weights for each block of m coordinates.
    a=F(power(scaled(A),p),S)
    b=F(power(scaled(B),p),S)
    w=[scaled(comb(m,k)*a**(m-k)*b**k) for k in range(M+1)]
    # Products of conditional Fourier coefficients on l blocks with s ones.
    vals={l:[scaled(c**(l*m)*(d/c)**s) for s in range(l*M+1)] for l in [4,6,7]}
    # Denominator bound via the ordinary weight enumerator.
    u=F(power(scaled(t,True),q,True),S)
    assert t>u>0
    D=((1+u)**(7*m)+7*(1+u)**(3*m)*(1-u)**(4*m))/8
    rhs=power(scaled(D,True),1/r,True)*power(512*S,p,True)
    @lru_cache(None)
    def pp(x):
        assert 0<x<=512*S
        return power(x,p)
    total=0
    nterms=0
    nwords=0
    images={f:reps(f) for f in (3,7)}
    for typ in (0,3,4,7):
        f=3 if typ in (3,4) else 7
        odd=int(typ in (3,7))
        right=list(classes(7-f,1-odd,M))
        mult=7 if f==3 else 1
        for x,p1 in classes(f,odd,M):
            for y,p2 in right:
                k=x+y
                s=sum(k)
                common=S+42*sum(vals[6][s-j] for j in k)+168*vals[7][s]
                score=0
                for H in images[f]:
                    z=common+7*sum(vals[4][k[i]+k[j]+k[a]+k[b]] for i,j,a,b in H)
                    score+=pp(z)
                total+=mult*p1*p2*prod(w[j] for j in k)*score*(30//len(images[f]))
                nterms+=len(images[f])
                nwords+=mult*p1*p2
    even=M//2+1
    odd=(M+1)//2
    assert nwords==even**7+7*even**4*odd**3+7*even**3*odd**4+odd**7
    # Numerator in units 1/(30*S**8), denominator in units 1/S**2.
    num=total
    den=rhs*30*S**6
    assert num>den
    print("length",7*m,"dimension",7*m-3,"t",t,"r",r)
    print("ordered tuples",nwords,"terms",nterms,"distinct power arguments",pp.cache_info().currsize)
    print("lower numerator",num)
    print("upper denominator",den)
    print("certified excess in billionths at least",10**9*(num-den)//den)
    print("PASS repeated-column parity witness")
if __name__=="__main__": certify()
