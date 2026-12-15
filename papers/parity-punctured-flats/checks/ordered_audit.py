"""Independent ordered-tuple audit. Optional, slower.
No permutation reduction. Integer scales certify the p-power ratio.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb,prod
if not __debug__:raise SystemExit("Run with assertions enabled.")
S=10**17
T=10**32
r=F(5341217,12500000)
p,q=(1-r)/(3*r),7*(1-r)/3
t=F(177,10000)
m=218
def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)
# Lower and upper log bounds by range-reduced odd-power series.
# Values are integers in units 1/T.
def nearlog(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    v=(T*z)//1
    n=v
    low=0
    for i in range(1,72,2):
        low+=2*n//i
        n=(n*v//T)*v//T
    # Each truncated multiplication introduces <1 grid unit and
    # division by the integer i also loses <1. For odd powers
    # through degree 71 the power error is at most 2*i units.
    # The remainder beyond degree 71 is <1 unit for T=10^32.
    return low,low+200
two=nearlog(F(2))
def logbounds(x):
    k=x.numerator.bit_length()-x.denominator.bit_length()
    x/=F(2)**k
    if x<1:k-=1;x*=2
    a,b=nearlog(x)
    return a+k*two[k<0],b+k*two[k>=0]
def pos_exp(x):
    assert 0<=x<=64*T
    # Lower and upper bounds on T exp(x/T), using x/(64 T) <= 1.
    lo=hi=a=b=T
    for i in range(1,36):
        d=i*64*T
        a=a*x//d
        b=(b*x+d-1)//d
        lo+=a;hi+=b
    hi+=1
    for _ in range(6):
        lo=lo*lo//T
        hi=(hi*hi+T-1)//T
    return lo,hi
def powgrid(z,p,up=False):
    u,v=logbounds(F(z))
    x=ceil(v*p) if up else floor(u*p)
    a,b=pos_exp(abs(x))
    if x>=0:return b if up else a
    return (T*T+a-1)//a if up else T*T//b
def marginal(x):
    row=[0,0]
    for h in range(8):
        w=sum(x^((h&j).bit_count()%2) for j in range(1,8))
        row[h%2]+=t**w
    return sum(row),(row[0]-row[1])/sum(row)
def masks():
    # Enumerate all 512 dual matrices directly.
    out=Counter()
    for a,b,c in product(range(8),repeat=3):
        cols=[a,b,a^b,c,c^a,c^b,c^a^b]
        out[tuple(i for i,v in enumerate(cols) if v)]+=1
    assert sum(out.values())==512
    return out
def check():
    A,c=marginal(0)
    B,d=marginal(1)
    HH=masks()
    assert HH[()]==1
    perm=sorted({h for h in HH if len(h)==4})
    six=[h for h in HH if len(h)==6]
    assert len(perm)==len(six)==7 and len(HH)==16
    vals={}
    for h,v in HH.items():
        l=len(h)
        if l in vals:continue
        vals[l]=[floor(v*S*c**(m*l)*(d/c)**k) for k in range(14*l+1)]
    P,Q,R=vals[4],vals[6],vals[7]
    assert all(HH[h]==HH[g] for h,g in product(HH,repeat=2) if len(h)==len(g))
    E=[comb(m,j) for j in range(15)]
    # Sum over all 15^4 choices of counts at columns 3,5,6,7.
    # The counts on the three unit columns have forced parities.
    hist=Counter()
    N=0
    assert all(h.count(0)+h.count(1)+h.count(3)>0 for h in perm)
    # For each of the seven masks write the positive count explicitly.
    assert set(perm)=={(0,2,4,6),(1,2,5,6),(3,4,5,6),(0,1,4,5),(0,2,3,5),(1,2,3,4),(0,1,3,6)}
    for c3,c5,c6,c7 in product(range(15),repeat=4):
        fixed=E[c3]*E[c5]*E[c6]*E[c7]
        a=c3+c5+c7;b=c3+c6+c7;u=c5+c6+c7
        for i in range(a%2,15,2):
            for j in range(b%2,15,2):
                left=S+P[i+a]+P[j+b]+P[i+j+c5+c6]
                num=fixed*E[i]*E[j]
                s=i+j+c3+c5+c6+c7
                left+=Q[s]
                for k in range(u%2,15,2):
                    n=s+k
                    W=(left+P[k+u]+P[i+c3+k+c6]+P[j+c3+k+c5]+P[i+j+k+c7]
                       +Q[n-i]+Q[n-j]+Q[n-c3]+Q[n-c5]+Q[n-c6]+Q[n-c7]+R[n])
                    hist[n,W]+=num*E[k]
                    N+=1
    assert N==21360375 and min(w for n,w in hist)>0
    assert sum(hist.values())>0
    # The common total weight fixes the product coefficient.
    a,b=powgrid(A,p),powgrid(B,p)
    sumw=Counter()
    pw={w:powgrid(F(w,S),p) for w in {w for n,w in hist}}
    for (n,w),v in hist.items():
        sumw[n]+=v*pw[w]
    low=sum(v*a**(7*m-n)*b**n for n,v in sumw.items())//T**(7*m)
    # Compute row enumerator by the 16 admissible parity patterns.
    u=F(powgrid(t,q,True),T)
    even=((1+u)**m+(1-u)**m)/2
    odd=((1+u)**m-(1-u)**m)/2
    z=even**7+7*even**4*odd**3+7*even**3*odd**4+odd**7
    z=F(ceil(z*T),T)
    high=(powgrid(z,1/r,True)*powgrid(512,p,True)+T-1)//T
    print("ordered tuples",N,"groups",len(hist))
    print("scaled numerator lower bound",low)
    print("scaled denominator upper bound",high)
    print("certified lower excess in billionths",10**9*(low-high)//high)
    assert (low-high)*10**9>1502*high
    print("PASS independent ordered count")
if __name__=='__main__':check()
