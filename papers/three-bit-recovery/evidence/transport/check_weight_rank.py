"""Second-prime rank-minor check and automatic differentiation of the signed cube."""
from itertools import product
from pathlib import Path
from functools import lru_cache
import json,sys
import numpy as np

p=1033
I=np.eye(4,dtype=np.int64)
zero=I*0
def inv(v):return pow(int(v)%p,-1,p)
def sqrt(x):return next(t for t in range(p) if t*t%p==x%p)
def adjmult(x,y):
    ret=list(x[::-1])
    for j in y:
        if ret and j==ret[-1]:ret.pop()
        else:ret.append(j)
    return min(tuple(ret),tuple(ret[::-1]))
def dot(a,b):return a@b%p
def inverse_det(a):
    """Return determinant and inverse over the prime field; no assumed pivot order."""
    n=len(a); m=np.concatenate([a.copy().astype(np.int64)%p,np.eye(n,dtype=np.int64)],axis=1);d=1
    for k in range(n):
        h=next((j for j in range(k,n) if m[j,k]),None)
        if h is None:return 0,None
        if h!=k:m[[h,k]]=m[[k,h]];d=-d
        d=d*int(m[k,k])%p;m[k]=m[k]*inv(m[k,k])%p
        v=m[:,k].copy();v[k]=0;m=(m-v[:,None]*m[k])%p
    return d%p,m[:,n:]
def large_product(a,b,p):
    # Exact integer sums in binary64; some Accelerate releases set flags
    # unrelated to returned values. Finite integer range is checked explicitly.
    bound=a.shape[1]*(p-1)**2
    assert bound<2**53
    with np.errstate(invalid='ignore',divide='ignore',over='ignore'):
        z=a.astype(float)@b.astype(float)
    assert np.isfinite(z).all() and np.all(z>=0) and np.all(z<=bound) and np.all(z==np.floor(z))
    return z.astype(np.int64)%p

def det_mod(a):
    m=a;f=1
    while len(m):
        k=min(48,len(m));g,b=inverse_det(m[:k,:k])
        if not g:return 0
        if k==len(m):return f*g%p
        u=large_product(m[k:,:k],b,p)
        m=(m[k:,k:]-large_product(u,m[:k,k:],p))%p
        f=f*g%p
    return f
def pivcols(a):
    m=a.copy().astype(np.int64)%p;out=[];i=0
    for j in range(m.shape[1]):
        if i==len(m):break
        h=next((k for k in range(i,len(m)) if m[k,j]),None)
        if h is None:continue
        m[[h,i]]=m[[i,h]];m[i]=m[i]*inv(m[i,j])%p
        if i+1<len(m):m[i+1:]=(m[i+1:]-m[i+1:,j,None]*m[i])%p
        i+=1;out.append(j)
    return out

def check(path):
    z=json.loads(path.read_bytes());ww=[v for k in range(6) for v in product(range(3),repeat=k) if all(a!=b for a,b in zip(v,v[1:]))]
    words=list(product([0,1],repeat=3));even=[x for x in words if sum(x)%2==0]
    v=sqrt(inv(3));g=sqrt(2*inv(3));rt=2*inv(g)%p
    assert rt*rt%p==6
    st=np.zeros((8,4,4),dtype=np.int64);ds=np.zeros((2,8,4,4),dtype=np.int64)
    tang=np.array([[1,0,-1],[0,1,-1]],dtype=np.int64)
    for j,x in enumerate(words):
        if x in even:
            st[j]=np.outer(I[even.index(x)],I[even.index(x)]);continue
        vec=np.zeros(4,dtype=np.int64);der=np.zeros((2,4),dtype=np.int64)
        for i in range(3):
            y=list(x);y[i]^=1;l=even.index(tuple(y));sign=(-1)**sum(x[:i])
            vec[l]=sign*v;der[:,l]=sign*tang[:,i]*inv(2*v)%p
        st[j]=np.outer(vec,vec)%p
        for k in range(2):ds[k,j]=(np.outer(der[k],vec)+np.outer(vec,der[k]))%p
    signs=np.array([[(-1)**v for v in x] for x in words])
    u=np.einsum('xi,xab->iab',signs,st)*inv(2*g)%p
    du=np.zeros((2,3,4,4),dtype=np.int64)
    for k in range(2):
        dg=-tang[k]*inv(2*g)%p
        # Differentiate the defining identity 2g_i O_i = sum_x x_i P_x.
        du[k]=(np.einsum('xi,xab->iab',signs,ds[k])-2*dg[:,None,None]*u)*inv(2*g)%p
    assert np.all((u@u-I)%p==0)
    @lru_cache(None)
    def val(k):
        if not k:return np.stack([I,zero,zero])
        d=val(k[:-1]);i=k[-1]
        return np.stack([dot(d[0],u[i])]+[(dot(d[t+1],u[i])+dot(d[0],du[t,i]))%p for t in range(2)])
    @lru_cache(None)
    def character(k):return np.array([(-1)**sum(x[i] for i in k) for x in words])
    # Reconstruct sparse algebraic face bases using this distinct field embedding.
    def basis(key):
        a=np.zeros((len(ww),len(z[key])),dtype=np.int64)
        for j,row in enumerate(z[key]):
            for ix,x,y in row:a[ix,j]=(x+rt*y)%p
        return a
    B,C=basis('B'),basis('C')
    baseval=np.stack([val(w)[0] for w in ww]);sc=np.stack([character(w) for w in ww]).T
    conB=np.concatenate((sc[1:],(baseval@(I-st[0])).reshape(len(ww),-1).T))
    conC=np.concatenate((sc[:1],(baseval@st[0]).reshape(len(ww),-1).T))
    assert len(pivcols(conB))==19 and len(pivcols(conC))==5
    assert not np.any(dot(conB,B)) and not np.any(dot(conC,C))
    assert len(pivcols(B.T))==75 and len(pivcols(C.T))==89
    pairs={}
    for i,a in enumerate(ww):
        for j,b in enumerate(ww):pairs.setdefault(adjmult(a,b),[]).append((i,j))
    rows=[];conditions=[]
    def symcoords(a):
        ii,jj=np.triu_indices(len(a));return a[ii,jj]*np.where(ii==jj,1,2)%p
    for k,uses in pairs.items():
        ii,jj=zip(*uses);s=symcoords(dot(B[list(ii)].T,B[list(jj)]));q=symcoords(dot(C[list(ii)].T,C[list(jj)]))
        signs=character(k);v=(val(k)+val(k[::-1]))*inv(2)%p
        for tag in ([0,1] if all(signs==1) else [0]):
            rows.append(np.r_[s,-q] if not tag else np.r_[s,q*0])
            # Independently build all scalar, off-block, tight-frame, stationary constraints.
            Pval=signs[:,None,None]*v[0] if not tag else st*0
            parts=[np.array([1 if not tag else -8]),((I-st)@Pval@st%p).ravel()]
            diag=8*v[0] if tag else zero.copy()
            diag-=np.einsum('xab,xba,xij->ij',st,Pval,st)
            parts.append(diag.ravel())
            for j in range(2):
                scalar=8*np.trace(v[j+1]) if tag else -sum(signs[i]*(np.trace(ds[j,i]@v[0])+np.trace(st[i]@v[j+1])) for i in range(8))
                parts.append(np.array([scalar]))
            conditions.append(np.concatenate(parts)%p)
    A=np.asarray(rows,dtype=np.int64)%p;constraints=np.asarray(conditions,dtype=np.int64).T
    piv=pivcols(constraints);assert len(piv)==7 and A.shape==(1847,6855)
    assert not np.any((constraints@A)%p)
    rest=np.delete(A,piv,axis=0)
    # det(Y diag(t) Y^T) nonzero implies Y has all 1840 independent rows.
    # Every floating sum here is an exact integer: inner dimension <=6855;
    # both factors are reduced residues and 6855*1032^2 < 2^53.
    assert rest.shape==(1840,6855) and rest.shape[1]*(p-1)**2<2**53
    for seed in range(10):
        t=np.random.default_rng(125+seed).integers(1,p,size=rest.shape[1])
        square=large_product((rest*t)%p,rest.T,p)
        det=det_mod(square)
        if det:break
    assert det
    print('PASS field',p,'sqrt(6) realization',rt,'face dimensions 75/89')
    print('PASS automatic first derivatives; independent compatibility rank',len(piv),'and zero composition')
    print('PASS 1840-square weighted Gram determinant',det,'mod',p,'seed',125+seed)
    print('PASS coefficient-map rank 1840, codimension 7, second prime')
if __name__=='__main__':
    default=Path(__file__).resolve().parents[1]/'frontier/three_bit_optimal.json'
    check(Path(sys.argv[1]) if len(sys.argv)>1 else default)
