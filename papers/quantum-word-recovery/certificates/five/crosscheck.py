"""Alternative exact check using Python, NumPy, CRT and explicit word permutations."""
from pathlib import Path
import gzip,sys,math
from fractions import Fraction as Q
from itertools import product,permutations
import numpy as np

def words():
    return [bytes(t) for d in range(7) for t in product(range(5),repeat=d) if all(a!=b for a,b in zip(t,t[1:]))]
def multiply(x,y):
    z=list(reversed(x))
    for b in y:
        if z and z[-1]==b:z.pop()
        else:z.append(b)
    return bytes(z)
def tag(w):
    return sum((w.count(i)%2)<<i for i in range(5))

def orbit(w):
    # Equal letters get equal ranks in order of first appearance.
    def key(z):
        return bytes(sorted(set(z),key=z.index).index(j) for j in z)
    return min(key(w),key(w[::-1]))
def init():
    W=words();ids={w:i for i,w in enumerate(W)}
    maps=[bytes.maketrans(bytes(range(5)),bytes(p)) for p in permutations(range(5))]
    perms=np.array([[ids[w.translate(p)] for w in W] for p in maps],dtype='int32')
    orbs={}
    tasks=[]
    for i,w in enumerate(W):
        # Hold the first factor in one representative orientation.
        _,j=np.unique(perms[:,i],return_index=True)
        if min(perms[:,i])!=i:continue
        t=np.array([orbs.setdefault(orbit(multiply(w,v)),len(orbs)) for v in W])
        tasks.append((j,t,perms[j,i]))
    assert len(tasks)==76 and sum(map(lambda x:len(x[0]),tasks))==6826
    assert len(orbs)==117765
    return W,perms,orbs,tasks

def primes(bound,m):
    q=2**28-1;P=1
    while P<=2*bound:
        if all(q%d for d in range(3,math.isqrt(q)+1,2)):
            assert m*(q-1)**2<2**63
            P*=q
            yield q
        q-=2
def coeffs(W,perms,o,tasks,arr):
    m,n=arr.shape
    # Every absolute aggregate before cancellation is bounded by B.
    B=int(np.max(abs(arr)))**2*m*n*n
    assert B>0
    P=1
    total=np.zeros(len(o),dtype=object)
    for q in primes(B,m):
        X=np.ascontiguousarray((arr%q).T)
        G=np.zeros(len(o),dtype='int64')
        assert n*n*q<2**63
        for j,indices,left in tasks:
            c=(X[left]@X.T)%q
            d=c[np.arange(len(j))[:,None],perms[j]].sum(axis=0)
            np.add.at(G,indices,d)
        total+=P*((G%q-total%q)*pow(P,-1,q)%q)
        P*=q
    assert P>2*B
    total=np.where(total*2>P,total-P,total)
    assert max(abs(total))<=B
    return total

def check(path):
    W,perms,o,tasks=init()
    with gzip.open(path,'rb') as f:
        a,b,s,m,n=map(int,f.readline().split())
        assert n==len(W) and m==76
        z=np.array(list(map(int,f.read().split())),dtype=np.int64).reshape(2,m,n)
    assert -(10**14)<=int(z.min())<=int(z.max())<=10**14
    c=Q(a,b)
    mask=np.array(list(map(tag,W)))
    alpha=np.column_stack([z[0][:,mask==j].sum(axis=1) for j in range(32)])
    assert np.all(alpha==alpha[:,:1]) and not z[1].sum(axis=1).any()
    scale=sum(int(x)**2 for x in z[0].sum(axis=1))
    F=coeffs(W,perms,o,tasks,z[0]);print('PASS modular F',flush=True)
    H=coeffs(W,perms,o,tasks,z[1]);print('PASS modular H',flush=True)
    h0=s1=d=0
    for w,i in o.items():
        A=Q(int(F[i]),scale)
        B=Q(int(H[i]),s*s)
        C=abs(32*A-(not w)) if tag(w)==0 else 0
        L=1-5*c/2 if not w else (5*c/2 if len(w)==1 else 0)
        R=abs(A-B-L)
        h0+=C
        s1+=2*C*len(w)
        d+=Q(2,5)*len(w)**2*(C+R)
    assert h0<Q(1,10**9) and s1<Q(1,10**8) and d<Q(1,10**7) and c+d<=Q(9,4)
    x=c+d+5*s1+3*s1*s1
    print('Exact repaired coefficient',x)
    assert x<=Q(97,50)
    print('PASS independent CRT check')
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions.")
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('five.gz'))
