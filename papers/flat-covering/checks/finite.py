"""Exact integer certificate of one common finite dictionary below 3/7.
No random choices or numerical logarithms enter these tests."""
from math import comb
from fractions import Fraction as Q
def multi(seq):
    a=1
    m=0
    for z in seq:
        a*=comb(m+z,z)
        m+=z
    return a
def run(N,a,r=None,required=True):
    assert 0<a<N and a%7==0
    C=comb(N,a)
    D=comb(N,3*a//7)
    P=[multi([(2**(3-k)-1)*(a//7)]+[2**(3-k)*(a//7)]*((1<<k)-1)) for k in [1,2,3]]
    if r is None:r=min((x.bit_length()-1-e)//k for k,x,e in zip([1,2,3],P,[12,18,23]))
    assert r>0
    V=Q(0)
    counts=1
    for k,u in enumerate(P,1):
        counts*=8-(1<<(k-1))
        V+=Q(counts**2 * 2**(k*(r+1)),u)
    assert V<Q(1,8)
    assert C>2**(r+7)
    assert Q(16*2**r,C)+4*V+Q(1,4)<1
    # At least C * 2^(-r-1) anchors, at most 4 D * 2^(-r) dictionary entries
    dim=C.bit_length()-1-r-1
    assert C>=2**(dim+r+1)
    m=dim+3
    numer=32*(dim+1)*D
    logbound=numer.bit_length()-r
    assert (1<<r)*(1<<logbound)>numer
    gain=3*m-7*logbound
    print("N",N,"ones",a,"checks",r,"floors",C.bit_length()-1,D.bit_length()-1)
    print("projection floors",*(u.bit_length()-1 for u in P),"variance upper millionths",int(V*10**6)+1)
    print("dim",m,"log2 dictionary <",logbound,"gain in 3m - 7log2(size) >",gain)
    if required:
        assert gain>0 and V<Q(10990,10**6) and D<5*2**13950
    return m,logbound
if __name__=='__main__':
    if not __debug__: raise SystemExit("Run with assertions")
    for a in [700,2800]:run(a*100,a,required=False)
    run(350000,3500,3256)

