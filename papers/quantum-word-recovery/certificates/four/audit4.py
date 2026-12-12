"""Independent symbolic coefficient audit. Requires NumPy. No positivity check."""
import itertools,sys,math,json,hashlib
from pathlib import Path
import numpy as np

def corners():
    W=[bytes(s) for k in range(7) for s in itertools.product(range(4),repeat=k) if all(i!=j for i,j in zip(s,s[1:]))]
    ind={w:i for i,w in enumerate(W)}
    assert len(W)==1457
    tables=[bytes.maketrans(bytes(range(4)),bytes(p)) for p in itertools.permutations(range(4))]
    maps=np.array([[ind[w.translate(t)] for w in W] for t in tables])
    out=np.full((len(W),len(W)),-1,dtype='int32')
    ids={}
    # Preserve orientation. Do not merge a product with its reverse.
    for i,w in enumerate(W):
        if min(maps[:,i])!=i:continue
        row=[]
        for v in W:
            s=list(reversed(w))
            for a in v:
                if s and s[-1]==a:s.pop()
                else:s.append(a)
            z=bytes(s)
            first=min(z.translate(t) for t in tables)
            row.append(ids.setdefault(first,len(ids)))
        for permutation in maps:
            out[permutation[i],permutation]=row
    assert out.min()==0
    print(len(ids),'oriented orbits, constructed by all 24 letter permutations',flush=True)
    return out,ids

def entry(z,b,J,n,corrections):
    p=z['p'+str(b)].tolist();q=sorted(set(range(len(J)))-set(p));m=len(q)
    t=int(z['t'+str(b)])
    T=z['G'+str(b)].tolist();G=np.empty((m,m),dtype=object)
    for i in range(m):
        a=i*(i+1)//2
        G[i,:i+1]=G[:i+1,i]=T[a:a+i+1]
    den=2*math.lcm(10**20,*(v[-1] for v in corrections))
    A=z['A'+str(b)].astype(object);B=z['B'+str(b)].astype(object)
    def evaluate(r):
        # Before reduction modulo r^2-3, the symbolic degree is at most three.
        C=-A-r*B
        K=J[np.ix_(q,q)]
        result=np.zeros(n,dtype=object)
        np.add.at(result,K.ravel(),G.ravel()*t**2)
        # Sparse row compression in the ordinary integer polynomial basis.
        CG=np.zeros((len(p),m),dtype=object)
        for k,row in enumerate(C):
            for j in np.flatnonzero(row):
                CG[k]+=row[j]*G[j]
        for a,v in [(J[np.ix_(p,q)],CG*t),(J[np.ix_(q,p)],CG.T*t),(J[np.ix_(p,p)],CG@C.T)]:
            np.add.at(result,a.ravel(),v.ravel())
        result*=den//10**20
        cols=[[(q[i],t)]+[(p[k],C[k,i]) for k in np.flatnonzero(C[:,i])] for i in range(m)]
        for _,i,j,x,y,d in corrections:
            num=(x+r*y)*(den//(2*d))
            for l,h in cols[i]:
                for u,f in cols[j]:
                    v=num*h*f
                    result[J[l,u]]+=v
                    result[J[u,l]]+=v
        print('block',b,'specialization',r,'checked',flush=True)
        return result
    x,y,w,u=map(evaluate,[0,1,-1,2])
    # Lagrange interpolation, evaluate at sqrt(3), retain six times both coordinates.
    return 9*(y+w)-12*x,6*x-3*y-5*w+2*u,6*den*t*t

def audit(path):
    print('SHA256',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    J,lut=corners()
    f=np.load(path,allow_pickle=False)
    corrections=json.loads(f['terms'].tobytes())
    assert all(v[0] in (0,1) for v in corrections)
    (x,y,d),(u,v,g)=[entry(f,b,J,len(lut),[t for t in corrections if t[0]==b]) for b in range(2)]
    e=0
    for s,i in lut.items():
        if all(s.count(a)%2==0 for a in range(4)):
            assert 16*x[i]==d*int(s==b'') and not y[i]
            e+=1
        assert x[i]*g-u[i]*d==d*g*(2*(len(s)==1)-(not s))
        assert y[i]*g-v[i]*d==d*g*((len(s)==1)-(not s))
    print('PASS',len(lut),'difference and',e,'normalization checks with orientation preserved')
if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    audit(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('four.npz'))
