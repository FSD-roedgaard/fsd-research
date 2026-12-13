"""Finite controls for the two-row stability proofs. The estimates for all n are analytical."""
import numpy as np
from itertools import combinations
from math import sqrt, sin, cos
from collections import Counter

np.seterr(all='ignore')
def parity(x):
    return (-1)**x.bit_count()
def eps(x,i):
    return parity(x%(1<<i))
def coord(x,i):
    return (-1)**((x>>i)&1)
def exact(n):
    # All the integer computations below fit even in 32 bits at n <= 8.
    N=1<<n
    rows={k:[x for x in range(N) if parity(x)==k] for k in (1,-1)}
    even,odd=rows[1],rows[-1]; d=len(even); ones=np.eye(d,dtype=np.int64)
    ix={x:k for row in (even,odd) for k,x in enumerate(row)}
    W=np.zeros((d,d),dtype=np.int64)
    for x in even:
        for i in range(n):
            y=x^(1<<i)
            W[ix[x],ix[y]]=eps(x,i)
            assert eps(x,i)==eps(y,i)
    assert np.array_equal(W@W.T,n*ones)
    for i in range(n):
        A=ones*np.array([coord(x,i) for x in even])
        C=(W*np.array([coord(x,i) for x in odd]))@W.T
        U=n*A+C
        D=n*A-C  # 2n D_i
        assert np.array_equal(U@U,4*n*(n-1)*ones)
        assert np.array_equal(D@D,4*n*ones)
        for x in even:
            y=x^(1<<i)
            assert np.array_equal(D[:,ix[x]],2*coord(x,i)*eps(x,i)*W[:,ix[y]])
        DW=D@W
        for x in odd:
            y=x^(1<<i)
            assert np.array_equal(DW[:,ix[x]],-2*n*coord(x,i)*eps(x,i)*ones[:,ix[y]])
    # Every choice of anchor makes both row isometries coincide in the ideal code.
    for z in range(N):
        endpoints=set()
        for x in range(N):
            for i,j in combinations(range(n),2):
                assert eps(x,i)*eps(x^(1<<i),j)==-eps(x,j)*eps(x^(1<<j),i)
            y=x
            for i in range(n):
                if (x^z)>>i&1:
                    assert parity(y)*coord(y,i)*eps(y,i)==parity(y^(1<<i))*coord(y^(1<<i),i)*eps(y^(1<<i),i)
                    y^=1<<i
            endpoints.add(y)
        assert endpoints=={z}
    # Check the complete two-step walk diagonalization in integer coordinates.
    Q=np.abs(W)
    X=np.array([[parity(a&x) for x in even] for a in range(d)],dtype=np.int64)
    assert np.array_equal(X@X.T,d*ones)
    assert np.array_equal(X@Q@Q.T,np.array([(n-2*a.bit_count())**2 for a in range(d)])[:,None]*X)
    assert max((n-2*a.bit_count())**2 for a in range(1,d))==(n-2)**2
    return even,odd,W

def psd(M,inv=False):
    lam,V=np.linalg.eigh((M+M.conj().T)/2)
    tol=1e-11*max(1.,np.max(lam))
    assert lam.min()>=-tol
    s=np.sqrt(np.where(lam<tol,0,lam))
    if inv:s=np.divide(1,s,out=np.zeros_like(s),where=s!=0)
    return (V*s)@V.conj().T

def hs(M):
    z=np.linalg.norm(M)
    assert np.isfinite(z)
    return z

def noisy(n,seed):
    rng=np.random.default_rng(seed)
    even,odd,W=exact(n)
    d=len(even)
    W=W/sqrt(n)
    rows={1:even,-1:odd}
    vec={x:U[:,k] for p,U in [(1,np.eye(d)),(-1,W)] for k,x in enumerate(rows[p])}
    P={x:np.outer(v,v) for x,v in vec.items()}
    beta=sqrt(1-1/n)
    B=[sum(coord(x,i)*P[x] for x in P)/(2*beta) for i in range(n)]
    # Lower-bound example with measured derivative.
    v=vec[0]; w=sqrt(n)*(B[0]@v-beta*v)
    assert abs(w@v)<1e-10 and abs(w@w-1)<1e-10
    z=1e-5
    R=np.eye(d)+(cos(z)-1)*(P[0]+np.outer(w,w))+sin(z)*(np.outer(w,v)-np.outer(v,w))
    b=R.T@B[0]@R
    assert abs(v@(b-B[0])@v/(2*d*z)-1/(d*sqrt(n)))<1e-5
    assert abs(beta*hs(b-B[0])**2/(4*n*d)-beta*(1-np.trace(b@B[0])/d)/(2*n))<1e-13
    # Deform odd basis vectors independently. Condition numbers vary.
    reg=[]
    for a in [0,.0001,.001,.01]:
        A={}
        for x,v in vec.items():
            h=v+a*(rng.normal(size=d)+1j*rng.normal(size=d))/sqrt(d)
            h/=hs(h)
            A[x]=np.outer(h,h.conj())/(2*d)
        xi=psd(sum(A.values()))
        Xi=psd(sum(A.values()),True)
        M={x:Xi@A[x]@Xi for x in A}
        Y=psd(xi)
        H={x:2*Y@M[x]@Y for x in M}
        K={p:psd(sum(H[x] for x in rows[p])) for p in rows}
        Ki={p:psd(sum(H[x] for x in rows[p]),True) for p in rows}
        E={x:Ki[parity(x)]@H[x]@Ki[parity(x)] for x in M}
        for p in rows:
            assert hs(sum(E[x] for x in rows[p])-np.eye(d))<1e-8
            assert hs((K[p]-Y)@Y)<=hs(K[p]@K[p]-xi)+1e-10
            for q in rows:
                Z=K[p]@K[q]-xi
                aggregate=sum(np.trace(E[x]@Z@E[y]@Z.conj().T).real for x in rows[p] for y in rows[q])
                assert abs(aggregate-hs(Z)**2)<1e-9
        xi_rows={x:psd(E[x]) for x in E}
        for x in M:
            for y in M:
                t=xi_rows[x]@K[parity(x)]@K[parity(y)]@xi_rows[y]
                assert abs(hs(t)**2-4*np.trace(A[x]@M[y]).real)<1e-8
        tests=[sum(coord(x,i)*A[x] for x in A) for i in range(n)]
        g=sum(np.trace(L@b).real/n for L,b in zip(tests,B))
        defect=beta-g
        assert defect>=-1e-10
        assert sum(np.trace(A[x]@M[x]).real for x in M)<=.5+1e-10
        # Noisy separate two-basis tests for the anchor averaging identity.
        basis={1:np.eye(d),-1:W}
        if a:
            G=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
            h,V=np.linalg.eigh(G+G.conj().T)
            basis[-1]=(V*np.exp(1j*a*h))@V.conj().T@W
        Q={x:np.outer(Z[:,j],Z[:,j].conj()) for p,Z in basis.items() for j,x in enumerate(rows[p])}
        X={}
        for i in range(n):
            D=sum(parity(x)*coord(x,i)*Q[x] for x in Q)/2
            h,V=np.linalg.eigh(D)
            sign=(V*np.where(h>=0,1,-1))@V.conj().T
            for p in rows:
                X[p,i]=sign@sum(p*coord(x,i)*eps(x,i)*Q[x] for x in rows[p])
        def paths(mask,p):
            Z=np.eye(d)
            for i in range(n):
                if mask>>i&1:
                    Z=X[p,i]@Z
                    p=-p
            return Z
        U={(mask,p):paths(mask,p) for mask in range(2*d) for p in rows}
        errs=[]
        for anchor in range(2*d):
            V={p:sum(np.kron(vec[x][:,None],U[anchor^x,p]@Q[x]) for x in rows[p]) for p in rows}
            for p in rows:
                assert hs(V[p].conj().T@V[p]-np.eye(d))<1e-9
            errs.append(hs((V[1]-V[-1])@xi))
        if a==0:assert max(errs)<1e-8
        reg.append(float(np.mean(np.square(errs))**.5))
        for i in range(n):
            def cost(mask,x):
                return hs((U[mask^1<<i,1]@X[-1,i]-U[mask,-1])@Q[x]@xi)**2
            z=sum(cost(anchor^x,x) for x in odd for anchor in range(2*d))
            w=sum(cost(mask,x) for mask in range(2*d) for x in odd)
            assert abs(z-w)<1e-8
    print("PASS dimension",d,"numerical rotation, folded pairs, row isometries. RMS discrepancy",np.round(reg,7))

def singular():
    # Test the Sylvester and product inequalities with arbitrary singular kernels.
    rng=np.random.default_rng(72627)
    for j in range(100):
        d=2+j%17
        def normal():
            return rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        U=np.linalg.qr(normal())[0]
        xi=(U*np.geomspace(1,1e-8,d))@U.conj().T
        xi/=hs(xi)
        Y=psd(xi)
        P=np.linalg.qr(normal())[0][:,:d//2]
        C=P@P.conj().T
        K=[psd(2*Y@D@Y) for D in [C,np.eye(d)-C]]
        for L in K:
            assert hs((L-Y)@Y)<=hs(L@L-xi)+1e-8
            for M in K:
                assert hs(L@M-xi)<=hs(L@L-xi)+sqrt(2)*hs(M@M-xi)+1e-8
    print("PASS 100 numerical complex singular balancing controls")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    for n in range(2,9):exact(n)
    print("PASS exact signed edges, squares, all anchors and two-step characters for n = 2 to 8")
    for n in (2,3,4,5):
        noisy(n,71367+n)
    singular()
    print("Finite checks only. No formal verification of the operator estimates.")

