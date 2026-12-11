"""Independent modular replay of the signed-square measurement certificates."""
from pathlib import Path
from fractions import Fraction as R
from itertools import product, permutations
from math import isqrt
from functools import lru_cache
import json,gzip,sys
import numpy as np

def check(path):
    b=json.loads(gzip.decompress(path.read_bytes()));r=b['r'];q=b.get('alphabet',2);N=q**r
    dep=b['d'];c=R(*b['c']);maximum=R(*b['target'])
    alphabet=list(product(range(r),range(1,q)))
    levels=[[()]]
    for _ in range(dep):
        levels.append([v+(s,) for v in levels[-1] for s in alphabet if not v or s[0]!=v[-1][0]])
    basis=sum(levels,[]);n=len(basis)
    def adj(v):return tuple((i,q-a) for i,a in reversed(v))
    def mul(x,y):
        out=list(x)
        for i,a in y:
            if out and i==out[-1][0]:
                _,j=out.pop(); a=(a+j)%q
            if a:out.append((i,a))
        return tuple(out)
    def abel(v):
        a=[0]*r
        for i,k in v:a[i]=(a[i]+k)%q
        return tuple(a)
    perms=list(permutations(range(r)));flips=list(product([1,-1],repeat=r)) if q>2 else [(1,)*r]
    @lru_cache(None)
    def canon(v):
        return min(tuple((p[i],k*f[i]%q) for i,k in w) for p in perms for f in flips for w in (v,adj(v)))
    keys={};ind=[];groups=[abel(w) for w in basis]
    for u in basis:
        for v in basis:
            k=canon(mul(adj(u),v));ind.append(keys.setdefault(k,len(keys)))
    ind=np.asarray(ind)
    def getintegers(data):
        assert all(len(row)==n for row in data)
        maxsum=sum(sum(abs(x) for x in row)**2 for row in data)
        ab=[]
        for row in data:
            s={mask:0 for mask in product(range(q),repeat=r)}
            for mask,x in zip(groups,row):s[mask]+=x
            ab.append(set(s.values()))
        def prime(p):return p>1 and all(p%j for j in range(2,isqrt(p)+1))
        mods=[1000003,1000033,1000037,1000039,1000081,1000099]
        z={k:0 for k in keys};M=1
        for p in mods:
            assert prime(p) and len(data)*(p-1)**2<2**63 and n*n*(p-1)<2**63
            v=np.asarray(data,dtype=np.int64)%p
            residues=np.zeros(len(keys),dtype=np.int64)
            np.add.at(residues,ind,((v.T@v)%p).ravel())
            inv=pow(M,-1,p)
            for k,idx in keys.items():z[k]+=M*((int(residues[idx])-z[k])*inv%p)
            M*=p
            if M>2*maxsum:break
        assert M>2*maxsum
        return {k:(v if 2*v<M else v-M) for k,v in z.items()},ab
    z,az=getintegers(b['F']);j,bz=getintegers(b['H'])
    assert all(len(s)==1 for s in az)
    assert all(sum(v)==0 for v in b['H'])
    denom=sum(sum(v)**2 for v in b['F']);scale=b['scale']**2
    P={k:R(v,denom) for k,v in z.items()};B={k:R(v,scale) for k,v in j.items()}
    S={k:N*v for k,v in P.items() if all(x==0 for x in abel(k))};S[()]-=1
    err={k:P[k]-B[k] for k in keys};err[()]-=1-c*r*(q-1)/q
    for axis,power in alphabet:err[canon(((axis,power),))]-=c/q
    assert sum(S.values())==sum(err.values())==0
    l1=sum(map(abs,S.values()));w=2*sum(len(k)*abs(v) for k,v in S.items())
    d=R(2,r)*sum(len(k)**2*abs(v) for h in [S,err] for k,v in h.items())
    assert l1<=R(1,2) and c+d<=R(9,4) and c+d+5*w+3*w*w<=maximum<2
    print('PASS independent CRT',r,'coordinates',q,'answers',n,'words',len(keys),'orbits; upper per sum',maximum)
if __name__=='__main__':
    files=[Path(f) for f in sys.argv[1:]] or sorted(Path(__file__).parent.glob('*.json.gz'))
    for path in files:check(path)
