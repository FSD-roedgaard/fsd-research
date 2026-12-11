"""A fixed-point integer interval certificate for the variational cutoff bracket."""
from fractions import Fraction as Q
from functools import lru_cache

UNIT=10**16

def ceiling(n,d):
    return -((-n)//d)

class Iv:
    __slots__=('lo','hi')
    def __init__(self,lo,hi):
        assert lo<=hi
        self.lo,self.hi=lo,hi
    def __add__(self,y):
        y=as_iv(y)
        return Iv(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):
        return Iv(-self.hi,-self.lo)
    def __sub__(self,y):
        return self+-as_iv(y)
    def __rsub__(self,y):
        return -self+y
    def __mul__(self,y):
        y=as_iv(y)
        prod=(self.lo*y.lo,self.lo*y.hi,self.hi*y.lo,self.hi*y.hi)
        return Iv(min(prod)//UNIT,ceiling(max(prod),UNIT))
    __rmul__=__mul__
    def divide(self,d):
        assert d>0
        return Iv(self.lo//d,ceiling(self.hi,d))
    def point(self):
        mid=(self.lo+self.hi)//2
        return Iv(mid,mid)
    def width(self):
        return self.hi-self.lo
    def bisect(self):
        mid=self.point().lo
        assert self.lo<mid<self.hi
        return Iv(self.lo,mid),Iv(mid,self.hi)
    def exp(self):
        return Iv(exp_point(self.lo).lo,exp_point(self.hi).hi)

def as_iv(x):
    if isinstance(x,Iv):
        return x
    f=Q(x)*UNIT
    return Iv(f.numerator//f.denominator,ceiling(f.numerator,f.denominator))

def span(a,b):
    return Iv(as_iv(a).lo,as_iv(b).hi)

@lru_cache(maxsize=20000)
def exp_point(t):
    assert abs(t)<=24*UNIT
    x=Iv(t,t).divide(32)
    # exp on |x|<=3/4. Tail after degree 20 <= 2 / 21! < 10^-16.
    term=as_iv(1)
    out=term
    for degree in range(1,21):
        term=(term*x).divide(degree)
        out=out+term
    out=out+Iv(-1,1)
    assert out.lo>0
    for _ in range(5):
        out=out*out
    return out

def L(alpha):
    m=alpha.numerator//alpha.denominator
    return as_iv((m+(alpha-m)**2)/alpha**2)

B=span('0.45125623407','0.45125623409')
c_lo=as_iv('1.58520106524')
c_hi=as_iv('1.58520106525')
def root_test(c):
    return (c*c).divide(2).exp()-1-c*c
assert root_test(c_lo).hi<0<root_test(c_hi).lo
# At the optimal c, beta=c/(1+c^2).
c=Iv(c_lo.lo,c_hi.hi)
assert (B.lo*(1+c*c).hi)<c.lo*UNIT and (B.hi*(1+c*c).lo)>c.hi*UNIT

def values(v,d,L0,derivatives=False):
    t=B*v
    et=t.exp()
    z=(1-L0)*v+d
    s=((1-L0)*v*v+2*v*d+d*d).divide(2)
    ne=(-s).exp()
    ed=(1+B*d)*et
    out=ed-(2+t)+(1+t)*ne
    if not derivatives:
        return out
    return out, B*ed-B+(B-(1+t)*z)*ne, B*et-(1+t)*(v+d)*ne

def feasible(alpha):
    ll=L(alpha)
    # For v<=1/16, Phi <= 1-e^(-x^2/2) + t^3/6
    #                          - e^(-x²/2)(L-B²)v²/2.
    assert (ll-B*B).lo>as_iv('0.07').hi
    assert (-as_iv(Q(12,5)**2/2)).exp().lo>as_iv(Q(1,20)).hi
    assert (B*B*B*as_iv(Q(1,16))).divide(6).hi < as_iv(Q(7,4000)).lo
    assert (B*as_iv(Q(12,5))).lo>(1+(B*as_iv(Q(1,16)))*(B*as_iv(Q(1,16)))*(B*as_iv(Q(1,16))).divide(6)).hi
    # For v>=3 or d>=9/4, t+2 <= exp(t)(1+B*d).
    assert (3*B).exp().lo > (3*B+2).hi
    assert (B*as_iv(Q(9,4))).lo>UNIT
    count=positive_boxes(ll,[(span(Q(1,16),3),span(0,Q(9,4)))])
    print('PASS all real x>=v>=0 at alpha',alpha,'with',count,'outward-rounded boxes')

def positive_boxes(ll,boxes):
    count=0
    while boxes:
        v,d=boxes.pop()
        count+=1
        val,dv,dd=values(v,d,ll,True)
        if val.lo>0:continue
        vc,dc=v.point(),d.point()
        lower=values(vc,dc,ll)+dv*(v-vc)+dd*(d-dc)
        if lower.lo>0:continue
        assert max(v.width(),d.width())>20, 'precision exhausted'
        if v.width()>d.width():
            boxes.extend((a,d) for a in v.bisect())
        else:
            boxes.extend((v,a) for a in d.bisect())
    return count

def contact():
    # L decreases with alpha. For every point in the enclosing alpha interval
    # exclude contact outside a narrow interior-v strip at d=x-v close to zero.
    ll=Iv(L(Q('3.3843546')).lo,L(Q('3.3843545')).hi)
    near=span('1.83','1.85')
    strip=span(0,'0.003')
    full=span(0,Q(9,4))
    count=positive_boxes(ll,[(span(Q(1,16),'1.83'),full),
                             (span('1.85',3),full),(near,span('0.003',Q(9,4)))])
    assert values(near,strip,ll,True)[2].lo>0
    v=near; d=as_iv(0); t=B*v; z=(1-ll)*v
    ne=(-(1-ll)*v*v).divide(2).exp()
    curvature=B*B*t.exp()+((1+t)*(z*z-(1-ll))-2*B*z)*ne
    assert curvature.lo>0
    assert values(as_iv('1.83'),d,ll,True)[1].hi<0
    assert values(as_iv('1.85'),d,ll,True)[1].lo>0
    print('PASS unique nonzero variational contact at x=v in (1.83,1.85);',count,'outside boxes')

if __name__=='__main__':
    # Rational branching boundaries and rational exponential bounds throughout.
    feasible(Q('3.3843545'))
    alpha=Q('3.3843546')
    at=values(as_iv('1.83914'),as_iv(0),L(alpha))
    assert at.hi<0
    print('PASS explicit violating continuum test x=v=91957/50000 at alpha',alpha)
    contact()
    print('PASS exact enclosure 3.3843545 <= lim U(q)/q <= 3.3843546')
