"""Exact, dependency-free check. Pairs (a,b) denote a+b*sqrt(radical)."""
import json,sys,itertools,hashlib
from pathlib import Path
from collections import defaultdict

RAD=6

def plus(x,y):return x[0]+y[0],x[1]+y[1]
def minus(x,y):return x[0]-y[0],x[1]-y[1]
def prod(x,y):return x[0]*y[0]+RAD*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def scale(x,k):return x[0]*k,x[1]*k
def sign(x):
    a,b=x
    if not b:return (a>0)-(a<0)
    if not a:return (b>0)-(b<0)
    if (a>0)==(b>0):return 1 if a>0 else -1
    ans=a*a-RAD*b*b
    assert ans!=0
    return (1 if a>0 else -1)*(1 if ans>0 else -1)

def check_gram(rows,chol,D,M):
    n=len(rows)
    assert D>0 and M>0 and len(chol)==n
    assert all(len(row)==n-i for i,row in enumerate(rows))
    assert all(len(row)==i+1 for i,row in enumerate(chol))
    margins=[]
    for i in range(n):
        tot=(0,0)
        for j in range(n):
            a,b=rows[min(i,j)][abs(i-j)]
            dot=sum(x*y for x,y in zip(chol[i],chol[j]))
            rem=(M*M*a-D*dot,M*M*b)
            if i==j:tot=plus(tot,rem)
            else:tot=minus(tot,scale(rem,sign(rem)))
        assert sign(tot)>0,('positive row residual failed',i)
        margins.append(tot)
    return len(margins)

def reduceword(u,v):
    w=list(u)
    for j in v:
        if w and w[-1]==j:w.pop()
        else:w.append(j)
    return tuple(w)

def words(r,d):
    return [w for l in range(d+1) for w in itertools.product(range(r),repeat=l) if all(a!=b for a,b in zip(w,w[1:]))]

def poly(q,basis,r,W):
    n=len(basis);assert len(q)==n
    # Convert basis*Gram*basis^T to the original word basis.
    rows=[]
    for i in range(n):
        block={}
        for j,B in enumerate(basis):
            z=q[min(i,j)][abs(i-j)]
            for idx,a,b in B:
                term=prod(z,(a,b))
                block[idx]=plus(block.get(idx,(0,0)),term)
        rows.append(block)
    coeff={}
    for i,B in enumerate(basis):
        for idx,a,b in B:
            for j,y in rows[i].items():
                w=reduceword(W[idx][::-1],W[j])
                coeff[w]=plus(coeff.get(w,(0,0)),prod((a,b),y))
    out={}
    for p in itertools.permutations(range(r)):
        for w,z in coeff.items():
            f=tuple(p[i] for i in w)
            out[f]=plus(out.get(f,(0,0)),z)
    return out

def run(path):
    global RAD
    raw=path.read_bytes();z=json.loads(raw);r=z['r'];RAD=z['radical'];section=z.get('section','endpoint')
    assert (r,z['degree'])==(3,5)
    if section=='endpoint':assert (RAD,z['t'])==(6,[3,1,2])
    else:assert section in ['low','high'] and RAD==({'low':3,'high':6}[section]) and z['alpha']==[0,-1,6] and z['beta']==[2,1,4]
    W=words(r,5);D=z['den'];M=z['chol_den']
    aa=check_gram(z['S'],z['S_chol'],D,M);bb=check_gram(z['Q'],z['Q_chol'],D,M)
    f=poly(z['S'],z['B'],r,W);h=poly(z['Q'],z['C'],r,W)
    scale_total=6*D
    support=set(f)|set(h)|{()}|{(0,),(1,),(2,)}
    for w in support:
        # (1-t)1 + (t/3)sum O_i at t=(3+sqrt6)/2
        if section=='endpoint':
            k=6;want=(-3,-3) if not w else (3,1) if len(w)==1 else (0,0)
        else:
            k=12;want=(0,-2) if not w else (2,1) if len(w)==1 else (0,0)
        v=f.get(w,(0,0));q=h.get(w,(0,0))
        assert scale(minus(v,q),k)==scale(want,scale_total),(w,'domination')
        if all(w.count(j)%2==0 for j in range(r)):
            assert scale(v,8)==((scale_total,0) if not w else (0,0)),(w,'normalization')
    print('PASS positive Gram certificate by exact squared-root-field diagonal dominance, rows',aa,'+',bb)
    print('PASS',len(support),'free-word identities. Degree 5. Arbitrary finite dimension.')
    if section=='endpoint':print('PASS fair three-bit coefficient upper 3+sqrt(6), attained at word success 1/2.')
    else:print('PASS universal fair support D >= -sqrt(%d)/6 + (2+sqrt(%d))*mean_bias/4'%(RAD,RAD))
    print('SHA-256',hashlib.sha256(raw).hexdigest())
if __name__=='__main__':
    p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('three_bit_optimal.json')
    run(p)
