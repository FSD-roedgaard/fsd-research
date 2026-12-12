"""Rational certificates for the prefix examples. Add --matrix for optional NumPy checks."""
from fractions import Fraction as Q
from math import isqrt, factorial
import sys
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def root_bound(x, bound=10**20):
    """Rational lower and upper bounds for nonnegative rational square roots."""
    assert x >= 0
    v = Q(x)
    k = isqrt((bound*bound*v.numerator)//v.denominator)
    lo, hi = Q(k, bound), Q(k+1, bound)
    assert lo*lo <= v < hi*hi
    return lo, hi

def cost_upper(x, y, h):
    """One pair rotation using exact positive semidefiniteness and a lower radical."""
    assert 0 < h <= x <= y
    t = h*(y-x+h)
    assert x*y-t == (x-h)*(y+h) >= 0
    if h == x:
        return h
    return (x+y-root_bound((x+y)**2-4*t)[0])/2

def simplex():
    n=4
    a=Q(0)
    for m in range(2,n+2):
        t=2-Q(m-2,n)
        a+=(t-root_bound(t*t-4*Q(m-1,n*n))[0])/2
    assert a<Q(1,2)
    assert 774**2<60*10000 and 640**2<41*10000 and 489**2<24*10000
    assert 774+640+489>1900
    print("PASS simplex n=4, 5A upper bound", a, "e/A >", Q(202,100))
    assert Q(1)/a>Q(202,100)

def skew():
    # Each loop handles a spectral value, not an enumeration of the physical tree.
    a=Q(213,1000)
    r,k=10**8,4096
    d=1 << (r*(k+1)).bit_length()
    assert d >= r*(k+1)+1 and (d & (d-1)) == 0
    h=(1-a)/k
    cost=a+sum(cost_upper(1-j*h,Q(1),h) for j in range(k))
    assert r*k*(1+h)+(1+r*a)+(d-r*(k+1)-1)==d
    succ_root_hi=1-(r+1-r*k*(root_bound(1+h)[1]-1)-root_bound(1+r*a)[1])/d
    assert 0<succ_root_hi<1
    ratio_lo=(1-succ_root_hi**2)*d/(r*cost)
    assert ratio_lo>Q(2845,1000)
    print("PASS finite spectral schedule, d =", d, "r =", r, "k =", k, "e/A > 2.845")
    e_lo=sum(Q(1,factorial(j)) for j in range(20))
    e_hi=e_lo+Q(21,20*factorial(20))
    c=Q(1,2-root_bound(e_lo)[0])
    c_hi=Q(1,2-root_bound(e_hi)[1])
    assert c>Q(284674,100000) and c_hi<Q(284675,100000)
    print("PASS limiting ratio 2.84674 < 1/(2-sqrt(exp(1))) < 2.84675")

def matrix():
    import numpy as np
    def close(a,b):
        np.testing.assert_allclose(a,b,rtol=2e-11,atol=2e-11)
    def tn(a):
        return sum(abs(np.linalg.eigvalsh(a)))
    def root(a):
        e,u=np.linalg.eigh(a)
        assert min(e)>-1e-12
        return (u*np.sqrt(e.clip(0)))@u.conj().T
    # Direct Helstrom distances from the simplex states.
    for n in range(2,13):
        v=(np.eye(n+1)-np.ones((n+1,n+1))/(n+1))*np.sqrt((n+1)/n)
        q=np.einsum("ij,ik->ijk",v,v)
        for m in range(2,n+2):
            t=2-(m-2)/n
            close((m-tn(q[0]-q[1:m].sum(axis=0)))/2,
                  (t-np.sqrt(t*t-4*(m-1)/n**2))/2)
    print("PASS numerical simplex matrix checks n=2..12")
    # A three-split matrix martingale, terminal spectrum fixed with two eigenvalues.
    # Its root is scalar, so the average terminal square root is also scalar.
    levels=[[np.eye(2)]]
    local=[]
    for h in (0.125,0.125,0.25):
        next_level=[]
        for p in levels[-1]:
            (x,y),u=np.linalg.eigh(p)
            for sign in [1,-1]:
                t=sign*np.sqrt(h*(y-x+h))
                child=u@np.array([[x,t],[t,y]])@u.T
                next_level.append(child)
            close(p,(next_level[-1]+next_level[-2])/2)
        local.append((x+y-np.sqrt((x+y)**2-4*h*(y-x+h)))/4)
        levels.append(next_level)
    # The commuting terminal assumption must fail in this tree.
    defect=max(np.linalg.norm(a@b-b@a) for a in levels[-1] for b in levels[-1])
    assert defect>1e-3
    print("PASS the three-split tree has noncommuting terminal matrices")
    n=3
    N=2**n
    blocks=[root(m/(2*N)) for m in levels[-1]]
    factors=np.concatenate(blocks,axis=1)
    seed=factors.T@factors
    t=np.trace(sum(blocks))/2
    close(sum(blocks),t*np.eye(2))
    dual=np.zeros_like(seed)
    for i,b in enumerate(blocks):
        dual[2*i:2*i+2,2*i:2*i+2]=t*b/N
    assert min(np.linalg.eigvalsh(dual-seed/N))>-1e-12
    povm0=np.kron(np.ones((N,N))/N,np.eye(2))
    close(np.einsum("ij,ji",povm0,seed),np.trace(dual))
    states=[]
    for x in range(N):
        sign=np.repeat([(-1)**bin(x&z).count('1') for z in range(N)],2)
        states.append(seed*np.outer(sign,sign)/N)
    for i in range(n):
        z=0
        for pref in range(1<<i):
            z+=tn(sum((-1)**((x>>i)&1)*states[x] for x in range(N) if x%(1<<i)==pref))
        close((1-z)/2,local[n-1-i])
    print("PASS numerical matrix martingale, physical Helstrom prefix scores and tight word primal/dual")

def control():
    # Deliberately move more mass than the donor has.
    try:
        cost_upper(Q(1,4), Q(1), Q(1,3))
    except AssertionError:
        print("PASS negative control rejected an inadmissible transfer")
    else:
        raise AssertionError("transfer accepted with a negative final eigenvalue")

if __name__=='__main__':
    simplex()
    skew()
    control()
    if '--matrix' in sys.argv:
        matrix()
