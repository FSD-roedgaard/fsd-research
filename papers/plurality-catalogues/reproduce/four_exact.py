"""Exact four-symbol local recognition and designated 21-set obstruction."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import json
from pathlib import Path
from four_moments import basis_rows,conditional,finite_diffs,shapes,comps,b
from four_symbol import four_score
def determinant(rows):
    if len(rows)==1:return rows[0][0]
    return sum(((-1)**j)*v*determinant([row[:j]+row[j+1:] for row in rows[1:]])
               for j,v in enumerate(rows[0]) if v)
def cramer(rows,rhs):
    return [determinant(rows)]+[determinant([list(row[:j])+[v]+list(row[j+1:]) for row,v in zip(rows,rhs)]) for j in range(len(rows))]
def scores(n,base,ps):
    k=22;m,d=divmod(n,4);M=tuple(m+(i<d) for i in range(4))
    row,tar=basis_rows(k,n)
    delta,*y=cramer([list(row(tuple(p))) for p in base],[k-max(p) for p in base])
    D=24*comb(n,4)
    common=D*(sum(a*b for a,b in zip(tar,y))-(k-1)*four_score(M)*delta)
    assert common.denominator==1
    return [delta]+[common.numerator+D*((k-max(p))*delta-sum(a*b for a,b in zip(row(p),y))) for p in ps]
def upper():
    activefile=Path(__file__).with_name('four-bases.json')
    tables=json.loads(activefile.read_text())
    finite=poly=0
    for d in (1,2,3):
        vals=[]
        for m in range(5,9):
            cs,_=conditional(4*m+d,1)
            v={int(a.index(1)<d):c for a,c in zip(comps(1,4),cs)}
            assert all(v[int(a.index(1)<d)]==c for a,c in zip(comps(1,4),cs))
            vals.append(v[1]-v[0])
        assert vals[0]>0 and min(finite_diffs(vals))>=0
    for d in range(4):
        bases=tables[f'22,{d}'];ps=shapes(22,d)
        for m in range((22-d+3)//4,60):
            n=4*m+d;M=tuple(m+(i<d) for i in range(4))
            if F(22-max(M),21)<four_score(M):
                feasible=[p for p in ps if all(a<=x for a,x in zip(p,M))]
                for base in bases:
                    vals=scores(n,base,feasible)
                    if vals[0] and min(v*vals[0] for v in vals)>=0: break
                else: raise ValueError(('finite',n))
            finite+=1
        for base in bases:
            vals=[scores(4*m+d,base,ps) for m in range(60,67)]
            if not vals[0][0]:continue
            sign=1 if vals[0][0]>0 else -1
            if all(min(finite_diffs([sign*a for a in vv]))>=0 for vv in zip(*vals)):
                poly+=len(ps)+1
                break
        else:raise ValueError(('tail',d))
    print("Order 22 automatically passes:",finite,"finite populations and",poly,"unbounded polynomial sign certificates.")
def witness():
    n=4000;m=n//4;k0=21
    M=(m,)*4
    ps=[(8,5,4,4),(9,4,4,4),(13,8,0,0)]
    def v(p):
        return [F(1),F(sum(comb(a,2) for a in p),comb(sum(p),2)),four_score(p)]
    rhs=v(M); rows=list(zip(*(v(p) for p in ps)))
    delta,*nums=cramer([list(x) for x in rows],rhs); ws=[F(v,delta) for v in nums]
    assert min(ws)>0 and sum(ws)==1
    @lru_cache(None)
    def prob(p,h):
        return [(a,b(p,a)) for a in comps(h,4) if all(x<=y for x,y in zip(a,p))]
    def value(p,k,a):
        ext=tuple(m-t for t in p)
        den=(k-1)*comb(k0,a)*comb(n-k0,k-a)
        return F(sum(x*y*(k-max(a0+b0,a1+b1,a2+b2,a3+b3))
             for (a0,a1,a2,a3),x in prob(p,a) for (b0,b1,b2,b3),y in prob(ext,k-a)),den)
    def z(k,a):
        return sum(w*value(p,k,a) for p,w in zip(ps,ws))
    cases=[z(k,a)-rhs[-1] for k in range(2,21) for a in range(k+1)]
    assert min(cases)>=0
    short=z(21,21)-rhs[-1];assert short<0
    print("n=4000 marked 21-set: weights",','.join(map(str,ws)))
    print("All",len(cases),"overlap classes through 20 pass; marked slack",short)
if __name__=='__main__':
    upper();witness()
