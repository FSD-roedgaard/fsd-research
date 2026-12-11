"""Exact certificate replay for finite binary tests in arbitrary Hilbert dimension."""
import argparse, gzip, json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import numpy as np

def words_upto(r,d):
    words=[()];level=words
    for _ in range(d):
        level=[v+(i,) for v in level for i in range(r) if not v or i!=v[-1]]
        words=words+level
    return words
def parity(w):
    tag=0
    for i in w:tag^=1<<i
    return tag
def product(x,y):
    k=0
    while k<min(len(x),len(y)) and x[k]==y[k]:k+=1
    return x[k:][::-1]+y[k:]
def relabel(w):
    dic={};return tuple(dic.setdefault(x,len(dic)) for x in w)
def orbit(w):
    # Symmetric under coordinate permutations, real and inversion-symmetric.
    return min(relabel(w),relabel(w[::-1]))
def gram(arr):
    # Limb split avoids machine integer overflow. Every scalar product below
    # has absolute partial sums <= n max(abs u) max(abs v).
    f=np.array(arr,dtype=np.int64); b=100000
    h=f//b;l=f-h*b
    for u,v in [(h,h),(h,l),(l,l)]:
        assert f.shape[0]*int(np.max(np.abs(u)))*int(np.max(np.abs(v)))<2**63
    hh=h.T@h;hl=h.T@l;ll=l.T@l
    return (hh.astype(object)*b+hl.astype(object)+hl.T.astype(object))*b+ll.astype(object)
def run(path):
    blob=json.loads(gzip.decompress(path.read_bytes()))
    r,d=blob['r'],blob['d'];N=1<<r;c=Q(*blob['c']);den=blob['scale']**2
    alphabet=blob.get('alphabet',2);N=alphabet**r
    import cyclic_words as cy
    w=cy.words_upto(r,d,alphabet);n=len(w);p=[cy.parity(v,r,alphabet) for v in w]
    # Verifying the character kernels costs only integral sums.
    F,H=blob['F'],blob['H']
    assert all(len(row)==n for row in F+H)
    assert len(F)>0 and len(H)>0
    for row in F:
        ss=[0]*N
        for a,i in zip(row,p): ss[i]+=a
        assert len(set(ss))==1
    assert all(sum(row)==0 for row in H)
    norm=sum(sum(row)**2 for row in F);assert norm>0
    G,J=gram(F),gram(H)
    a,b=defaultdict(int),defaultdict(int)
    for i,x in enumerate(w):
        for j in range(i+1):
            k=(orbit(product(x,w[j])) if alphabet==2 else cy.orbit(cy.product(x,w[j],alphabet),alphabet));m=(1 if i==j else 2)
            a[k]+=m*int(G[i,j]);b[k]+=m*int(J[i,j])
    A={k:Q(v,norm) for k,v in a.items()}
    B={k:Q(v,den) for k,v in b.items()}
    # Group-averaging produces constant coefficients on each full orbit.
    # Aggregated coefficients have exactly the same l1 after taking abs.
    h={k:N*v for k,v in A.items() if cy.parity(k,r,alphabet)==0}
    h[()]-=1
    R={k:A[k]-B[k] for k in A}
    R[()]-=1-c*r*(alphabet-1)/alphabet
    for axis_power in range(1,alphabet):
        k=cy.orbit((axis_power-1,),alphabet)
        R[k]-=c*r/alphabet
    assert sum(h.values())==sum(R.values())==0
    h0=sum(abs(v) for v in h.values())
    s=2*sum(abs(v)*len(k) for k,v in h.items())
    deficit=Q(2,r)*sum(abs(v)*len(k)**2 for vec in (h,R) for k,v in vec.items())
    assert h0<=Q(1,2) and c+deficit<=Q(9,4)
    repaired=c+deficit+5*s+3*s*s
    target=Q(*blob['target'])
    assert repaired<=target<2
    print('coordinates =',r,'alphabet =',alphabet,'degree =',d,'basis words =',n)
    print('Formal measurement coefficient per sum =',c)
    print('Normalization defect L1 <',float(h0)+1e-16)
    print('Normalization vector bound <',float(s)+1e-16)
    print('Quadratic risk defect <',float(deficit)+1e-16)
    print('PASS rational positive-square certificate and exact relative-defect repair')
    print('PROVED word error / sum coordinate errors <=',target)
    print('PROVED fair word error / mean coordinate error <=',r*target)
    return repaired
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('file',type=Path,nargs='?',default=Path(__file__).with_name('four_bit_sos.json.gz'));run(p.parse_args().file)
