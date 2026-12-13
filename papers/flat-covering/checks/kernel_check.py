"""Exact rational rate bounds. No floating-point or entropy package."""
from fractions import Fraction as Q
from functools import lru_cache
def plus(*pairs):
    return sum(p[0] for p in pairs),sum(p[1] for p in pairs)
def times(k,p):
    return (k*p[0],k*p[1]) if k>=0 else (k*p[1],k*p[0])
def ratio(x,y):
    assert 0<x[0]<=x[1] and 0<y[0]<=y[1]
    return x[0]/y[1],x[1]/y[0]
@lru_cache(None)
def raw(t):
    # enclosure of -ln(t) on [1/2,1] with 72 terms
    assert Q(1,2)<=t<=1
    z=1-t
    S=sum(z**j/j for j in range(1,73))
    return S,S+z**73/(73*t)
def neglog(t):
    assert 0<t<=1
    count=0
    while t<Q(1,2):
        t*=2
        count+=1
    return plus(raw(t),times(count,raw(Q(1,2))))
def entropy(masses):
    assert sum(masses)==1
    return plus(*(times(v,neglog(v)) for v in masses if v))
def fmt(Qint,places=14):
    p=10**places
    a=int(p*Qint[0]);b=-((-p*Qint[1])//1)
    def dec(u):return '%d.%0*d'%(u//p,places,u%p)
    return '['+dec(a)+', '+dec(b)+']'
def cert(d,p,e,b,lo,hi):
    # e = P(zero tag | X=1), b = P(nonzero tag | X=0)
    m=2**d-1
    cond=[[1-b]+[b/m]*m,[e]+[(1-e)/m]*m]
    mass=[1-p,p]
    q=Q(0)
    for x in (0,1):
        q+=mass[x]*sum(cond[x][u] for u in range(m+1) if x^(u&1))
    h=entropy(mass)
    a=entropy([q,1-q])
    s=times(Q(1,d),plus(*(times(mass[x],entropy(cond[x])) for x in (0,1))))
    cost=plus(a,times(-1,s))
    gain=plus(h,times(-1,s))
    rate=ratio(cost,gain)
    assert Q(lo)<rate[0]<=rate[1]<Q(hi)<Q(m-1,2*m)
    print('d',d,'p',p,'e',e,'b',b,'q',q)
    print('h,a,s in bits',*(fmt(ratio(z,raw(Q(1,2)))) for z in (h,a,s)))
    print('ratio',fmt(rate),'strictly between',lo,'and',hi)
    if d==3:
        print('fraction of earlier interval removed',fmt(times(Q(91,4),plus((Q(3,7),Q(3,7)),times(-1,rate))),10))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions')
    cert(3,Q(1,100),Q(0),Q(0),'0.42730079','0.42730080')
    cert(3,Q(10544,10**6),Q(1,72000000),Q(679,10**9),'0.42729823688929','0.42729823688930')
    cert(3,Q('0.01054446'),Q('0.0000000138596'),Q('0.000000679007'),'0.42729823688902','0.42729823688903')
    print('PASS')
