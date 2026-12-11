"""Exact finite checks of the Gram, signed kernel and fixed-fiber bounds."""
from fractions import Fraction
from math import comb, exp, log, log2
from itertools import product
import json

population = getattr(int, "bit_count", lambda n: bin(n).count("1"))

def binomial(x, j):
    if j < 0:
        return 0
    if x < 0:
        return (-1)**j * comb(j-x-1, j)
    return comb(x, j) if j <= x else 0

def gram(m, d, x):
    return sum((-1)**(d-i)*comb(d, i)*binomial(x+i,d)*binomial(x+i-m,d) for i in range(d+1))

def krawtchouk(m, weight, index):
    return sum((-1)**i*binomial(index,i)*binomial(m-index,weight-i) for i in range(weight+1))

def spectrum(m, values):
    return [sum(values[w]*krawtchouk(m,w,j) for w in range(m+1))/2**m for j in range(m+1)]

def endpoint(m, d):
    t=[gram(m,d,w-1) for w in range(m+1)]
    assert t[0] == (-1)**d*comb(m+d,d)
    assert sum(v*v for v in t[1:]) == comb(2*d,d)*comb(m+d,2*d+1)
    for w,v in enumerate(t):
        assert v == sum(comb(d+j,j)*binomial(d-m,d-j)*binomial(w-1,j) for j in range(d+1))
    p=[Fraction(v,t[0]) for v in t]
    coeff=spectrum(m,p)
    assert sum(comb(m,j)*coeff[j] for j in range(m+1)) == 1
    assert all(v==0 for v in coeff[d+1:])
    if 3*d<=m:
        assert sum(comb(m,j)*abs(coeff[j]) for j in range(d+1))<=3*6**d
    eps=max(abs(v) for v in p[1:])
    vals=[(eps+(-1)**w*p[w])/(1+eps) for w in range(m+1)]
    kh=spectrum(m,vals)
    assert kh[0]==eps/(1+eps)
    assert all(v>=0 for v in vals)
    for j in range(1,m+1):
        assert kh[j] == coeff[m-j]/(1+eps)
    assert vals[0]==1
    return kh

def dense(k,m):
    return Fraction(1) if k>=m else Fraction(1,2**(m-k))

def audit():
    count=0
    for m in range(2,23):
        gs=[]
        for d in range(1,m):
            endpoint(m,d)
            gs.append([gram(m,d,i) for i in range(m)])
            count+=1
        assert all(sum(x*y for x,y in zip(a,b))==0 for i,a in enumerate(gs) for b in gs[:i])
    return count

def kernel_tests():
    cases=0
    negative=0
    for m in range(2,4):
        for d in range(1,m):
            w=endpoint(m,d)
            for val in product((-1,1),repeat=2**m):
                shape=sum(val[c]*val[e]*w[population(c ^ e)] for c in range(2**m) for e in range(2**m))/2**m
                assert shape>=0
                if len(set(val))==1:
                    assert shape==1
                cases+=1
            negative+=sum(v<0 for v in w)
    # First sizes with genuinely signed kernels. Their spectra are checked for
    # every frequency, including characters attaining the least eigenvalue.
    high=[]
    for m in range(5,14):
        d=m//3 if m>=6 else 2
        ker=endpoint(m,d)
        neg=[j for j,q in enumerate(ker) if q<0]
        high.append((m,d,neg))
        for u in range(m+1):
            val=sum(ker[w]*krawtchouk(m,w,u) for w in range(m+1))
            assert val>=0
    assert any(row[2] for row in high)
    return cases,negative,high

def finite_gate_control():
    # Check an explicit actual decoder family and both fixed cache fibers.
    m=2
    query=[[sum(((c>>i)&1)*((r>>i)&1)*((r>>(m+i))&1) for i in range(m))%2
            for r in range(2**(2*m))] for c in range(2**m)]
    k=1
    # Full checksum bank answers all four masks, using zero or one product.
    cnt=[0,0]; w=endpoint(m,1)
    for z in (0,1):
        phases=[]
        for r in range(16):
            choices=[0, query[1][r], query[2][r], z]
            v=[(-1)**(q[r]^a) for a,q in zip(choices,query)]
            density=sum(v[c]*v[e]*w[population(c ^ e)] for c in range(4) for e in range(4))/4
            assert density>=0
            if query[3][r]==z:
                assert density==1
                cnt[z]+=1
            phases.append(v)
        for c in range(4):
            for e in range(4):
                inner=Fraction(sum(v[c]*v[e] for v in phases),16)
                assert abs(inner)<=dense(2*k,population(c ^ e))
    return cnt

def J(b):
    return ((1+b)*log(1+b)+(1-b)*log(1-b))/(2*log(2))

def lower(alpha):
    gap=1-2*alpha
    left,right=0.,min(1/3,gap/log2(12))
    for _ in range(65):
        p=(left+right)/2
        if J(p)>gap-p*log2(12):right=p
        else:left=p
    return J((left+right)/2)

if __name__=='__main__':
    enumerated=audit()
    signs,negative,high=kernel_tests()
    print(json.dumps(dict(gram_endpoint_cases=enumerated,
          spectral_sign_checks=signs,fully_enumerated_small_negative_coefficients=negative,
          verified_signed_kernel_weight_levels=high,
          records_on_two_fibers=finite_gate_control(),
          bounded_lower_curve={str(x):round(lower(x),12) for x in [.1,.2,.25,.3,.35,.4,.45,.49,.499]},
          coefficient_dyadic_lower=round(1/(2*log(2)*log2(12)**2),12)),indent=2))
