"""Finite rank inputs for the extraction proof. All arithmetic integral modulo p."""
from itertools import product
from math import isqrt,prod
if not __debug__: raise SystemExit("run without -O")
p=1009
assert all(p%k for k in range(2,isqrt(p)+1))
def rank(rows):
    piv={}
    for row in rows:
        v=[a%p for a in row]
        for j in range(len(v)):
            if not v[j]: continue
            if j in piv:
                v=[(a-v[j]*b)%p for a,b in zip(v,piv[j])]
            else:
                u=pow(v[j],-1,p)
                piv[j]=[a*u%p for a in v]
                break
    return len(piv)
def mult(A,B):
    return [[sum(a*b for a,b in zip(r,c))%p for c in zip(*B)] for r in A]
for n,l in [(3,5),(4,6)]:
    N=2**n; d=N//2; bits=range(n)
    ev=[x for x in range(N) if bin(x).count("1")%2==0]
    def s(x,i):return 1-2*((x>>i)&1)
    def action(i,x,y):
        if x==y:return (n-1)*s(x,i)
        return sum(s(x^2**a,i)*prod(s(x,u) for u in range(a))*prod(s(y,u) for u in range(b))
            for a,b in product(bits,repeat=2) if x^2**a==y^2**b)//2
    r=next(h for h in range(p) if h*h%p==n*(n-1))
    O=[[[action(i,x,y)*pow(r,-1,p)%p for y in ev] for x in ev] for i in bits]
    I=[[int(i==j) for j in range(d)] for i in range(d)]
    assert all(mult(a,a)==I for a in O)
    full=[];cyc=[];layer=[((),I)]
    for k in range(l+1):
        for w,A in layer:
            full.append([prod(s(x,i) for i in w) for x in range(N)]+sum(A,[]))
            cyc.append([1]+[a[0] for a in A])
        if k==l-1: assert rank(cyc)==d+1
        if k<l: layer=[(w+(i,),mult(A,O[i])) for w,A in layer for i in bits if not w or w[-1]!=i]
    assert rank(full)==N+d*d
    print('PASS',n,'bits, cyclic rank at length <=',l-1,d+1,'simultaneous rank at length <=',l,N+d*d,'prime',p,'root',r)
# The three-bit contact factors span the kernel; membership is checked separately.
import json
from pathlib import Path
C=json.loads((Path(__file__).resolve().parents[1]/'certificates'/'three'/'three_bit_optimal.json').read_bytes())['C']
rows=[]
for col in C:
    row=[0]*94
    for j,a,b in col: row[j]+=a+174*b
    rows.append(row)
assert rank(rows)==len(rows)==89
print('PASS three-bit residual factors have full rank 89')
