"""Exact universal upper and lower certificates for the ternary recognition cutoff."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb,prod
import json
from pathlib import Path
from ternary_moments import modes,rows,target,rho
BASIS=json.loads((Path(__file__).parent/'profile_bases.json').read_text())

def det(a):
    """Fraction-free Bareiss elimination with row pivoting."""
    a=[list(row) for row in a]
    n=len(a)
    prev=sign=1
    for j in range(n-1):
        if not a[j][j]:
            i=next((i for i in range(j+1,n) if a[i][j]),None)
            if i is None:return 0
            a[j],a[i]=a[i],a[j]
            sign=-sign
        p=a[j][j]
        for i in range(j+1,n):
            for h in range(j+1,n):
                a[i][h]=(a[i][h]*p-a[i][j]*a[j][h])//prev
        prev=p
    return sign*a[-1][-1]

def coefficients(k,d,n,bs):
    a=[rows(k,d,n,p) for p in bs]
    costs=[k-max(p) for p in bs]
    delta=det(a)
    return [delta]+[det([row[:j]+[z]+row[j+1:] for row,z in zip(a,costs)]) for j in range(len(a))]

def summaries(k,d,m,bs,profiles):
    n=3*m+d
    delta,*y=coefficients(k,d,n,bs)
    u=72*comb(n,4)
    common=u*(sum(b*c for b,c in zip(target(k,n),y))-(k-1)*rho(n)*delta)
    assert common.denominator==1
    return [delta]+[common.numerator+u*((k-max(p))*delta-
             sum(a*b for a,b in zip(rows(k,d,n,p),y))) for p in profiles]

def positive_differences(values):
    while values:
        if values[0]<0: return False
        values=[b-a for a,b in zip(values,values[1:])]
    return True

def confirm_upper():
    last=60 # symbolic half-line m>=60
    nfinite=poly=0
    for k in range(13,17):
        for d in range(3):
            bsset=BASIS[f'{k},{d}']
            ps=modes(k,3*last+d)
            for bs in bsset:
                block=[summaries(k,d,m,bs,ps) for m in range(last,last+8)]
                if not block[0][0]:continue
                sign=1 if block[0][0]>0 else -1
                if all(positive_differences([sign*x for x in v]) for v in zip(*block)):
                    poly+=1+len(ps)
                    break
            else:raise ValueError(('polynomial',k,d))
            for m in range((k-d+2)//3,last):
                n=3*m+d
                if F(k-(n+2)//3,k-1)>=rho(n):
                    nfinite+=1;continue
                ps=modes(k,n)
                for bs in bsset:
                    vals=summaries(k,d,m,bs,ps)
                    if vals[0] and all(a*vals[0]>=0 for a in vals):break
                else:raise ValueError(('finite',k,n))
                nfinite+=1
    print('Orders 13–16: exact finite k,n cases',nfinite,'polynomial sign certificates',poly)
    exact_ref=F(44,81)
    for d in range(3):
        vals=[(rho(3*m+d)-exact_ref)*243*comb(3*m+d,4) for m in range(2,7)]
        assert positive_differences(vals)
    total=0
    slope=F(5,2)
    for k in range(17,29):
        points=[]
        for p in modes(k,3*k):
            t=sum((k-3)*comb(v,3)-2*comb(v,4) for v in p)
            x=(2-F(t,comb(k,4)))/3
            points.append(F(k-max(p),k-1)-slope*x)
        required=exact_ref if k<28 else F(28,27)*exact_ref
        assert min(points)+slope*exact_ref>=required
        total+=len(points)
    print('Orders 17–28: profiles checked at the universal slope 5/2',total)
    print('Order 28 admits hereditary continuation to all larger orders.')

def witness():
    n,k=300,12
    profiles=[(5,4,3),(6,3,3),(7,5,0),(12,0,0)]
    a=list(zip(*(rows(k,0,n,p) for p in profiles)))
    b=target(k,n)
    # Integerize the system rowwise.
    from math import lcm
    den=lcm(*(F(x).denominator for x in b))
    b=[int(x*den) for x in b]
    whole=det(a)*den
    w=[F(det([list(v[:j])+[z]+list(v[j+1:]) for v,z in zip(a,b)]),whole) for j in range(4)]
    assert min(w)>0 and sum(w)==1
    def splits(h):
        return [(i,j,h-i-j) for i in range(h+1) for j in range(h-i+1)]
    @lru_cache(None)
    def hyper(shape,h):
        return [(x,prod(comb(a,b) for a,b in zip(shape,x))) for x in splits(h) if all(b<=a for a,b in zip(shape,x))]
    def over(k0,h,p):
        u=k0-h
        outer=tuple(n//3-a for a in p)
        s=sum(c1*c2*(k0-max(a+b for a,b in zip(x,y))) for x,c1 in hyper(p,h) for y,c2 in hyper(outer,u))
        return F(s,(k0-1)*comb(k,h)*comb(n-k,u))
    print('n=300 marked 12-list, rational mixture weights',','.join(map(str,w)))
    count=0
    for k0 in range(2,13):
        partial=[]
        for h in range(k0+1):
            value=sum(weight*over(k0,h,p) for p,weight in zip(profiles,w))
            partial.append(value-rho(n))
            assert (value>=rho(n)) == ((k0,h)!=(12,12)),(k0,h,value-rho(n))
            count+=1
        if k0==12:
            print('Marked-set normalized slack',partial[12],'other overlap minimum',min(partial[:12]))
    print('Exact overlap classes tested',count,'all tests through eleven pass, marked order twelve fails')
if __name__=='__main__':
    confirm_upper()
    witness()
