"""Exact algebraic certificates on mixed records and the ill-conditioned star family."""
from itertools import product
import sympy as s
from sympy import Rational as Q

def run_example(labels,diag,den,tag):
    d=len(labels); n=max(labels)+1; I=s.eye(d)
    H=s.Matrix(d,d,lambda i,j:0 if labels[i]==labels[j] else Q((-1)**(i+j)*(1+(i+j+tag)%3),den))
    assert all(sum(abs(H[i,j]) for j in range(d))<=Q(3,8) for i in range(d))
    W=I+H; A=s.diag(*diag)
    Y=A*W*A; masks=[s.diag(*(int(t==x) for t in labels)) for x in range(n)]
    R=[A*W*b*W*A for b in masks]
    T=sum(z.trace() for z in R); e=T-Y.trace()
    assert e>0 and all((Y-z)*m==s.zeros(d) for z,m in zip(R,masks))
    count=0
    for signs in product((-1,1),repeat=n-1):
        sg=(1,)+signs
        if all(k==1 for k in sg):continue
        z=sum((k*b for k,b in zip(sg,masks)),s.zeros(d))
        signed=sum((k*b for k,b in zip(sg,R)),s.zeros(d))
        p=(T-(z*signed).trace())/2
        bound=signed.charpoly().as_poly().intervals(eps=Q(1,10**18))
        tr_abs_upper=sum(mult*max(abs(lo),abs(hi)) for (lo,hi),mult in bound)
        lower=(T-tr_abs_upper)/2
        assert 0<=lower<=p<=e
        assert 2*lower*e-lower**2>=e*p
        count+=1
    return count

def main():
    # Rationally normalized signed star. Small Rayleigh quotients use one basis vector.
    for k in range(12,70):
        t=Q(1,k)
        overlap2=t**2*(1+t**4)**2/((1+7*t**6)*(t**2+t**4))
        assert 1-t**2 < overlap2 < 1
        e=7*t**2+7*t**6
        assert e/(t**4*(1+t**2))>6*k**2
        assert 7*t**2 < Q(3,8)**2
    print('PASS 58 rational full-support star scales; relative Gram degeneracy and inverse spectral margin diverge')
    n=0
    for args in [
      ([0,1,2],[1,Q(1,4),Q(1,90)],15,0),
      ([0,1,2,3],[1,Q(1,3),Q(2,5),Q(1,100)],31,1),
      ([0,0,1,2,2],[1,Q(1,11),Q(1,200),Q(3,4),Q(2,19)],31,2),
      ([0,1,2,3,4],[1,Q(1,211),Q(2,17),Q(2,3),Q(3,7)],31,2),
      ([0,1,1,2,3,3],[1,Q(1,17),Q(4,5),Q(1,1600),Q(1,9),Q(1,23)],48,3)]:
        n+=run_example(*args)
    print('PASS',n,'binary partitions on exact mixed and pure contact records; rational real-root enclosures for the per-question quadratic')
if __name__=='__main__':main()
