"""Exact coefficient and positivity verifier for the four-coordinate inequality.

Python >=3.9, NumPy. All proof checks use arbitrary-precision integers or
bounded integer operations. Cholesky is used solely to propose integer factors.
"""
from pathlib import Path
from math import gcd, isqrt, lcm
import numpy as np
import json, sys

def words():
    all_words = [()]
    layer = [()]
    for _ in range(6):
        layer = [x+(i,) for x in layer for i in range(4) if not x or x[-1] != i]
        all_words.extend(layer)
    return all_words

def label(w):
    ids = {}
    return tuple(ids.setdefault(i, len(ids)) for i in w)

def orbit(u, v):
    # u^* v in the free product of four order-two groups.
    k = 0
    while k < min(len(u), len(v)) and u[k] == v[k]:
        k += 1
    w = u[k:][::-1] + v[k:]
    return min(label(w), label(w[::-1]))

def orbit_table(W):
    ids = {}
    J = np.empty((len(W),len(W)), dtype=np.int64)
    for i,u in enumerate(W):
        for j in range(i+1):
            w = orbit(u,W[j])
            J[i,j] = J[j,i] = ids.setdefault(w,len(ids))
    return J, list(ids)

def maxabs(A):
    return max(abs(int(A.min())), abs(int(A.max())))

def dot(A,B):
    assert A.dtype == B.dtype == np.int64
    assert A.shape[1] == B.shape[0]
    assert A.shape[1]*maxabs(A)*maxabs(B) < 2**63
    return (A@B).astype(object)

def mul(A,G):
    # Limb split of the signed integer Gram.
    m = 10**8
    hi,lo = np.divmod(G,m)
    hi,mid = np.divmod(hi,m)
    return (dot(A,hi)*m + dot(A,mid))*m + dot(A,lo)

def add(n,j,values):
    out = np.zeros(n,dtype=object)
    assert values.dtype == object
    np.add.at(out,j.ravel(),values.ravel())
    return out

def load_basis(z,h):
    p,A,B,t,G = [z[v+str(h)] for v in ('p','A','B','t','G')]
    t = int(t)
    assert t>0 and A.dtype==B.dtype==G.dtype==p.dtype==np.int64
    assert len(set(p.tolist()))==len(p) and p.min()>=0 and p.max()<1457
    q=np.array([i for i in range(1457) if i not in set(p.tolist())])
    m=len(q)
    assert A.shape==B.shape==(len(p),m)
    assert G.shape==(m*(m+1)//2,)
    H=np.empty((m,m),dtype=np.int64)
    i,j=np.tril_indices(m)
    H[i,j]=G
    H[j,i]=G
    return p,q,A,B,t,H

def initial_poly(p,q,A,B,t,G,J,n):
    # Basis columns are e_q - E_p (A+B sqrt(3))/t. This computes the
    # coefficients of the averaged polynomial after multiplying by t^2 10^20.
    X=-mul(A,G)
    Y=-mul(B,G)
    K=J[p[:,None],p]
    U=J[p[:,None],q]
    V=J[q[:,None],q]
    a=add(n,V,G.astype(object))*t**2 + 2*t*add(n,U,X)
    b=2*t*add(n,U,Y)
    a+=add(n,K,-X@A.T-3*Y@B.T)
    b+=add(n,K,-X@B.T-Y@A.T)
    return a,b

def verify_positive(G,bounds):
    # The integer matrix L has arbitrary provenance. We only use exact tests
    # on its product. Propose L by floating Cholesky of G/10^20-10^-10 I.
    m=len(G)
    L=np.rint(np.linalg.cholesky(G.astype(float)/10**20-1.e-10*np.eye(m))*10**14).astype(np.int64)
    base=10**6
    hi,lo=np.divmod(L,base)
    hh=dot(hi,hi.T)
    hl=dot(hi,lo.T)
    ll=dot(lo,lo.T)
    # Numerator over 10^28 of G/10^20 - L L^T/10^28.
    rem=G.astype(object)*10**8-((hh*base+hl+hl.T)*base+ll)
    slack=2*rem.diagonal()-np.abs(rem).sum(axis=1)
    assert min(slack) > 9*10**17
    assert max(bounds) < 10**17
    print('  exact Gram slack > 9/10^11, absolute correction row sums < 1/10^11',flush=True)

def block(z,h,J,n,terms):
    p,q,A,B,t,G = load_basis(z,h)
    a,b=initial_poly(p,q,A,B,t,G,J,n)
    print('block',h,'dimension',len(q),'interpolation denominator',t,flush=True)
    D=lcm(10**20, *(d for _,_,_,_,d in terms))
    a*=D//10**20
    b*=D//10**20
    height=10**70
    root=isqrt(3*height**2)
    bounds=[0]*len(q)
    basis=[]
    for k,i in enumerate(q):
        col=[(int(j),-int(x),-int(y)) for j,x,y in zip(p,A[:,k],B[:,k]) if x or y]
        col.append((int(i),t,0))
        basis.append(col)
    for i,j,c,e,d in terms:
        assert 0<=i<len(q) and 0<=j<len(q) and d>0
        # A term represents (c+e sqrt(3))/d times the symmetrized product.
        # The two orders have identical orbit labels. Charge the entire
        # absolute value to each affected row, even for off-diagonal terms.
        u=((abs(c*height+e*root)+abs(e))*10**28+d*height-1)//(d*height)
        bounds[i]+=u
        if i!=j:bounds[j]+=u
        c*=D//d
        e*=D//d
        for r,x,y in basis[i]:
            for s,v,w in basis[j]:
                u=x*v+3*y*w
                f=x*w+y*v
                k=J[r,s]
                a[k]+=c*u+3*e*f
                b[k]+=c*f+e*u
    verify_positive(G,bounds)
    return a,b,D*t*t

def run(path):
    assert __debug__, 'do not use python -O'
    J,orbs=orbit_table(words())
    assert len(orbs)==22451
    z=np.load(path,allow_pickle=False)
    terms=json.loads(z['terms'].tobytes())
    assert all(len(row)==6 and all(type(v)==int for v in row) and row[0] in (0,1) for row in terms)
    print('orbits',len(orbs),'corrections',len(terms),flush=True)
    (a,b,D),(c,e,E)=[block(z,k,J,len(orbs),[r[1:] for r in terms if r[0]==k]) for k in (0,1)]
    # Here and throughout a coefficient is the SUM on a permutation and
    # reversal orbit, so the singleton target is four times the per-letter one.
    even=0
    for i,w in enumerate(orbs):
        if all(w.count(j)%2==0 for j in range(4)):
            assert 16*a[i]==D*(w==()) and b[i]==0, ('normalization',w)
            even+=1
        l=(2 if len(w)==1 else -1 if not w else 0)
        m=(1 if len(w)==1 else -1 if not w else 0)
        assert a[i]*E-c[i]*D==l*D*E and b[i]*E-e[i]*D==m*D*E, ('difference',w)
    assert even==2159
    print('PASS all 22451 difference and 2159 even-parity normalization identities')
    print('PASS C_4 <= 4 + 2 sqrt(3), exactly, conditional only on the operator argument')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions are required')
    run(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('four.npz'))
