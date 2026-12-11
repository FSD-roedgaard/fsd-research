"""Exact small-population controls of the two manuscript reductions."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from math import comb,factorial

def polynomial_count(cells, anchors, draws, cap):
    # Coefficient of x^draws for unordered additional marked labels.
    coefficients=[1]+[0]*draws
    for n,u in zip(cells,anchors):
        if u>cap:return 0
        terms=[comb(n-u,i) for i in range(min(n-u,cap-u,draws)+1)]
        coefficients=[sum(coefficients[j-h]*terms[h] for h in range(min(j,len(terms)-1)+1))
                      for j in range(draws+1)]
    return coefficients[draws]

def mean_max(cells,anchors,h):
    draws=h-sum(anchors)
    denominator=comb(sum(cells)-sum(anchors),draws)
    return h-F(sum(polynomial_count(cells,anchors,draws,u) for u in range(h)),denominator)

def colors_of(cells):
    return tuple(i for i,n in enumerate(cells) for _ in range(n))

def brute_conditional(cells,anch,h):
    colors=colors_of(cells)
    pins=[]
    for a,count in enumerate(anch):pins.extend([i for i,s in enumerate(colors) if s==a][:count])
    t=list(combinations([i for i in range(len(colors)) if i not in pins],h-len(pins)))
    return F(sum(max(Counter(colors[i] for i in tuple(pins)+row).values()) for row in t),len(t))

def anchored():
    cases=0;checks=0
    for q,n in [(3,8),(3,9),(4,12),(5,14),(6,12)]:
        cells=tuple((n+i)//q for i in range(q))
        for A in product(range(4),repeat=q):
            if sum(A)>3 or any(a>m for a,m in zip(A,cells)):continue
            for h in range(max(2,sum(A)),min(5,n)+1):
                assert mean_max(cells,A,h)==brute_conditional(cells,A,h)
                cases+=1
        if n%q==0:
            h=4 if q==4 else 5
            base=[0]*q
            two=[mean_max(cells,[u,v]+[0]*(q-2),h) for u,v in [(1,1),(2,0)]]
            three=[mean_max(cells,list(z)+[0]*(q-3),h) if all(z[i]<=cells[i] for i in range(3)) else None
                   for z in [(1,1,1),(2,1,0),(3,0,0)]]
            if None in three:continue
            d=two[1]-two[0];b=three[1]-three[0];a=three[2]-3*three[1]+2*three[0]
            assert d
            if h==4:assert a==F((4-q)*cells[0],n-3)
            p=F(cells[0]-1,n-1);t=p*F(cells[0]-2,n-2)
            overall=mean_max(cells,base,h)
            assert overall==two[0]+d*p==three[0]+3*b*p+a*t
            checks+=1
    print('PASS',cases,'finite conditioned expected maxima by independent subset enumeration;',checks,'pair/triple moment identities')

def fall(n,k):
    if n<k:return 0
    return factorial(n)//factorial(n-k)

def no_background_by_count(bg,a,b):
    # Distinct a sampled marks, followed by b IID draws, none in special cell.
    q=len(bg)
    return F(polynomial_count(bg,[0]*q,a,1),comb(sum(bg),a))*F(fall(q-a,b),q**b)

def cdf_checks():
    checked=0
    for q in [3,4]:
        for cells in product(range(3),repeat=q):
            k=sum(cells)
            if k<3:continue
            colors=colors_of(cells)
            for a in range(0,min(k,4)+1):
                for b in range(0,3):
                    denom=comb(k,a)*q**b
                    numer=sum(len(v+w)==len(set(v+w)) for z in combinations(range(k),a)
                              for v in [tuple(colors[i] for i in z)]
                              for w in product(range(q),repeat=b))
                    assert F(numer,denom)==no_background_by_count(cells,a,b)
                    checked+=1
    print('PASS',checked,'without-replacement plus independent-exterior no-collision probabilities')

if __name__=='__main__':
    anchored()
    cdf_checks()
