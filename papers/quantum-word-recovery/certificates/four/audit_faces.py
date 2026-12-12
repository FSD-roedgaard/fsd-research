"""Check the full contact faces, and audit positivity independently.

Run next to four.npz and audit_positive.cpp with NumPy and a C++17 compiler.
"""
import itertools, json, math, subprocess, tempfile, os
from pathlib import Path
import numpy as np
base=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("assertions required")
z=np.load(base/'four.npz',allow_pickle=False)
def weight(k):
    return bin(k).count('1')
# Each column of V/2 is a stored unit vector. The normalized Helstrom
# reflection has numerator V Z_i V^T and denominator 4 sqrt(3).
V=np.zeros((8,16),dtype=np.int64)
for j,x in enumerate([k for k in range(16) if weight(k)%2==0]):
    V[j,x]=2
    for i in range(4):V[j,x^(1<<i)]=(-1)**weight(x & ((1<<i)-1))
assert np.array_equal(V@V.T,8*np.eye(8,dtype=np.int64))
O=np.array([(V*[1-2*((k>>i)&1) for k in range(16)])@V.T for i in range(4)])
assert (O@O==48*np.eye(8,dtype=np.int64)).all()
W=[w for d in range(7) for w in itertools.product(range(4),repeat=d) if all(i!=j for i,j in zip(w,w[1:]))]
assert len(W)==1457
# Evaluation at O multiplied by 48^3, represented as X+Y sqrt(3).
X=[];Y=[]
for w in W:
    S=np.eye(8,dtype=np.int64)
    for i in w:S=S@O[i]
    d=len(w)
    if d%2==0:
        X.append(S*(48**(3-d//2)));Y.append(0*S)
    else:
        Y.append(S*(4*48**(2-d//2)));X.append(0*S)
X=np.array(X);Y=np.array(Y)
assert max(abs(int(X.min())),int(X.max()),abs(int(Y.min())),int(Y.max()))<=48**3
ev=np.array([[math.prod(s[i] for i in w) for w in W] for s in itertools.product([1,-1],repeat=4)],dtype=np.int64)
def rank(M):
    M=M%1009
    n=0
    for k in range(M.shape[1]):
        ix=np.flatnonzero(M[n:,k])
        if not len(ix):continue
        i=n+ix[0];M[[i,n]]=M[[n,i]]
        v=M[n]*pow(int(M[n,k]),-1,1009)%1009
        M[n+1:]=(M[n+1:]-M[n+1:,k:k+1]*v)%1009
        n+=1
    return n
root=next(k for k in range(1009) if k*k%1009==3)
print('sqrt(3) mod 1009 =',root,flush=True)
terms=json.loads(z['terms'].tobytes())
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'audit'
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(base/'audit_positive.cpp'),'-o',str(exe)],check=True)
    for h,N in [(1,9),(0,71)]:
        V1,V2=[(H[:,:,0] if h else H[:,:,1:].reshape(1457,56)).T for H in (X,Y)]
        K=np.vstack([ev[:1] if h else ev[1:],V1])
        J=np.vstack([0*ev[:1] if h else 0*ev[1:],V2])
        p,A,B,t,G=[z[v+str(h)] for v in ('p','A','B','t','G')]
        t=int(t)
        q=np.delete(np.arange(len(W)),p)
        assert len(p)==N
        assert rank(K[:,p]+root*J[:,p])==N
        assert t<10**6 and max(abs(int(Q.min())) for Q in (A,B))<2*10**6
        assert max(abs(int(Q.max())) for Q in (A,B))<2*10**6
        assert 4*48**3*N*2*10**6<2**63
        assert np.array_equal(t*K[:,q], K[:,p]@A+3*(J[:,p]@B))
        assert np.array_equal(t*J[:,q], K[:,p]@B+J[:,p]@A)
        print('PASS exact basis, block',h,'rank',N,'dimension',len(q),flush=True)
        # Verify all correction contributions independent of their signs.
        # Bound alpha by a dyadic with exponent -50 using the exact
        # order in Q(sqrt(3)), checking both inequalities by squaring.
        def positive(a,b):
            if b>=0:return a>=0 or 3*b*b>a*a
            return a>0 and a*a>3*b*b
        sums=[0]*len(q)
        for hh,i,j,a,b,d in terms:
            if h!=hh:continue
            l=0;r=2**50
            while l+1<r:
                m=(l+r)//2
                if all(positive(m*d+s*a*2**50,s*b*2**50) for s in [1,-1]):r=m
                else:l=m
            assert all(positive(r*d+s*a*2**50,s*b*2**50) for s in [1,-1])
            sums[i]+=r
            if i!=j:sums[j]+=r
        assert max(sums)*10**11<2**50
        n=len(q)
        H=np.zeros((n,n),dtype=np.int64)
        u,v=np.tril_indices(n);H[u,v]=G;H[v,u]=G
        H=H[::-1,::-1].copy()
        L=np.rint(np.linalg.cholesky(H.astype(float)*1.e-20-2.e-10*np.eye(n))*10**13).astype('int64')
        subprocess.run([str(exe),str(n)],input=H.tobytes()+L.tobytes(),check=True)
print('PASS both complete face descriptions and independent positivity')
