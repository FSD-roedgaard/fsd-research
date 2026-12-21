"""Finite adversarial controls for repeated Bernoulli trials. CPython >=3.10, standard library.
No dependence on archive code. Exact except the clearly marked decimal section.
"""
from fractions import Fraction as Q
from decimal import Decimal as D, getcontext
from math import comb, factorial, prod
from itertools import product
from functools import cache
from collections import defaultdict
assert __debug__

@cache
def z(a,b):
    """Arcsine integral p^a(1-p)^b."""
    f=factorial
    return Q(f(2*a)*f(2*b),4**(a+b)*f(a)*f(b)*f(a+b))
def cosines(x,J):
    v=[1,x]
    for _ in range(2,J+1):v.append(2*x*v[-1]-v[-2])
    return v
def posterior(a,b,J):
    # Fourier coefficients by the ODE sin(theta) R'=(b-a+t cos(theta)) R
    t=a+b
    v=[Q(1),Q(a-b,t+1)]
    for j in range(1,J):
        v.append((2*(a-b)*v[j]-(t-j+1)*v[j-1])/(t+j+1))
    return v

npoly=nchi=0
for k in range(1,21):
    w=[comb(k,l)*z(l,k-l) for l in range(k+1)]
    assert sum(w)==1
    r=[posterior(l,k-l,k+1) for l in range(k+1)]
    # Check ODE by independently integrating explicit Chebyshev coefficients.
    pol=[[1],[-1,2]]
    for j in range(2,k+2):
        a=pol[-1]+[0];b=pol[-2]+[0,0]
        pol.append([4*a[h-1]-2*a[h]-b[h] for h in range(j+1)])
    for l,j in product(range(k+1),range(1,k+2)):
        assert sum(c*z(l+i,k-l) for i,c in enumerate(pol[j]))==z(l,k-l)*r[l][j]
    lam=[Q(1)]
    for j in range(k+1):lam.append(lam[-1]*Q(k-j,k+j+1))
    assert lam[k]*comb(2*k,k)==1 and lam[k+1]==0
    for j in range(1,k+2):
        assert sum(w[l]*r[l][j]**2/4 for l in range(k+1))==lam[j]/8
        nchi+=1
    # k+1 exact nodes prove the polynomial identity at these k, including atoms.
    for i in range(k+1):
        p=Q(i,k)
        weights=[comb(k,l)*p**l*(1-p)**(k-l) for l in range(k+1)]
        values=cosines(2*p-1,k+1)
        for j in range(1,k+2):
            assert sum(weights[l]*r[l][j] for l in range(k+1))==lam[j]*values[j]
            npoly+=1
print("Exact conditional spectral identities on interpolation nodes",npoly,"chi-square identities",nchi,"PASS")

def binlaw(n,p):
    return [comb(n,j)*p**j*(1-p)**(n-j) for j in range(n+1)]
nl=0
for m in [2,4,8]:
    n=m*m;h=n//4
    for p in (Q(0),Q(1,7),Q(1,2),Q(1)):
        prefix,tail=binlaw(h,p),binlaw(n-h,p)
        first=[Q(0)]*n
        second=[Q(0)]*n
        d=Q(0)
        for i,pi in enumerate(prefix):
            for j,pj in enumerate(tail):
                w=pi*pj
                u,v=4*i,i+j
                d+=abs(u-v)*w/n
                for l in range(min(u,v),max(u,v)):
                    first[l]+=w*(1 if v<u else -1)
                    second[l]+=w
        assert sum(second)/n==d
        assert sum(y-x*x for x,y in zip(first,second))/n<=d<=Q(3,2*m)
        nl+=1
print("Exact coupled prefix integrations (including endpoints)",nl,"PASS")

# Multidirection controls covering every sign vector for the smallest m=16 grid.
# Fourier recurrence exact, irrational grid basis and predictions at 75 decimal digits.
getcontext().prec=75
def decimal(q):return D(q.numerator)/D(q.denominator)
m=16;N=128;ell=N-m+1
x=(D(2)+D(2).sqrt()).sqrt()/2
grid=cosines(x,m-1)
assert max(abs(grid[i]+grid[8-i]) for i in range(9))<D("1e-68")
def tilt(v,i):
    return 2*v[ell]/m+sum(D(2*(m-d))*grid[i*d%m]*(v[ell-d]+v[ell+d]) for d in range(1,m))/(m*m)
def tilted_sums(v):
    return [tilt(v,i) for i in range(2,7)]
d=D("0.5")
largest=D(0);nc=0;nsh=0
for t in [0,1,2,95,96,97,98,100,126,127,128,129,512,2048,8192,16384,65536,2**20]:
    for a in sorted({0,min(1,t),t//8,t//4,t//2,3*t//4,7*t//8,max(0,t-1),t}):
        r=posterior(a,t-a,N+1)
        v=list(map(decimal,r))
        p=[decimal((2*r[h]+r[abs(h-1)]+r[h+1])/4) for h in range(N+1)]
        A,B=tilted_sums(v),tilted_sums(p)
        for signs in product((-1,1),repeat=5):
            Z=1+d*sum(i*j for i,j in zip(signs,A))
            Q1=p[0]+d*sum(i*j for i,j in zip(signs,B))
            q=Q1/Z
            assert 0<q<1
            sm=D(0)
            for i,sign in enumerate(signs):
                other=(Q1-2*d*sign*B[i])/(Z-2*d*sign*A[i])
                assert 0<other<1
                sm+=(other-q)**2/(other*(1-other))
            u=sm*N*N/(d*d)
            if t<97:
                assert u<D('1e-60')
                nsh+=1
            assert 0<=u<100000
            largest=max(largest,u);nc+=1
print("75-digit angular controls, history-sign cells",nc,"early invisible cells",nsh)
print("Max N^2 sum chi-square / delta^2 in sampled cells","%.8g"%largest,"PASS")
print("Finite controls only. Neither all histories nor asymptotic minimax optimality are certified by this script.")
