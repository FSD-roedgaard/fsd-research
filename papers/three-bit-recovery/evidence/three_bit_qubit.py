"""Exact fair three-bit supported frontier with qubit records and accessible classical flags."""
from itertools import product,combinations
import sympy as s
from math import isqrt
def sign_exact(expr):
    expr=s.expand(expr)
    if expr == 0: return 0
    scale=10**12
    lower=upper=s.Rational(0)
    for term in s.Add.make_args(expr):
        coeff,root=term.as_coeff_Mul()
        if root == 1:
            lower+=coeff; upper+=coeff
            continue
        assert root.exp == s.Rational(1,2) and root.base.is_Integer
        v=isqrt(int(root.base)*scale**2)
        a=coeff*s.Rational(v,scale); b=coeff*s.Rational(v+1,scale)
        lower+=min(a,b); upper+=max(a,b)
    assert lower>0 or upper<0,(expr,lower,upper)
    return 1 if lower>0 else -1
def best(xs):
    maximum=None
    for x,a in xs:
        if maximum is None or sign_exact(x-maximum)>0:
            maximum=x; record=x,a
    return record
def tables():
    m0=sorted((sum(x) for x in product([-1,1],repeat=3)),reverse=True)
    three=[0,3,2*s.sqrt(5),6,4*s.sqrt(3)]
    by={t:[] for t in range(1,9)}
    for T in by:
        by[T].append((s.Rational(sum(m0[:T]),3*T),'0'))
    for m in [1,2,3]:
        scalar=[sum(x) for x in product([-1,1],repeat=3-m)]
        signs=list(product([-1,1],repeat=m-1))
        blocks=[(z,i) for z in scalar for i in range(len(signs))]
        assert len(blocks)==4
        for ks in product(range(3),repeat=4):
            T=sum(ks)
            if T==0: continue
            base=sum(z*k for (z,i),k in zip(blocks,ks))
            singles=[sum(k==1 and j==i for (z,j),k in zip(blocks,ks)) for i in range(len(signs))]
            if m==1: vec=singles[0]
            elif m==2: vec=2*s.sqrt(sum(n*n for n in singles))
            else: vec=three[sum(singles)]
            by[T].append((s.sympify(base+vec)/(3*T),f'{m}/{ks}'))
    return {t:best(candidates) for t,candidates in by.items()}
def hull(rows):
    points=[(s.Rational(1,t),rows[t][0],t) for t in range(8,0,-1)]
    out=[]
    for p in points:
        while len(out)>=2:
            x,y=out[-2],out[-1]
            if sign_exact((y[1]-x[1])*(p[0]-y[0])-(p[1]-y[1])*(y[0]-x[0]))>0: break
            out.pop()
        out.append(p)
    return out
if __name__=='__main__':
    rows=tables()
    for t,(g,profile) in rows.items():print(t,g,profile)
    print('Upper hull',hull(rows))
