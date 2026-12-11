"""Exact certificate of robust 22-cutoff. No third-party libraries."""
from fractions import Fraction as F
from math import comb, prod
from profile_tools import profiles, value
R=F(5,8); slope=F(11,5)

def four_score(p):
    k=sum(p)
    excess=(k-3)*sum(comb(v,3) for v in p)-2*sum(comb(v,4) for v in p)-prod(p)
    return (2-F(excess,comb(k,4)))/3

def run():
    # For short lists the IID-uniform independent catalogue achieves the limit value.
    for k in range(2,23): assert value((0,0,0,0),k,0)>=R
    assert value((0,0,0,0),4,0)==R
    cases=0
    for k in range(23,41):
        intercept=R if k<40 else R*F(40,39)
        for p in profiles(k,4):
            cost=F(k-p[0],k-1)
            assert cost>=slope*(four_score(p)-R)+intercept,(k,p)
            cases+=1
    print("Upper tail:",cases,"profile inequalities at slope 11/5; 40-set hereditary margin.")
    ps=[(8,5,5,4),(9,5,4,4)]; weights=[F(301,3152),F(2851,3152)]
    assert all(w>0 for w in weights) and sum(weights)==1
    def z(k,a):
        return sum(w*value(p,k,a) for w,p in zip(weights,ps))
    local=[z(k,a)-R for k in range(2,22) for a in range(k+1)]
    assert min(local)==0
    gap=R-z(22,22)
    assert gap==F(31,22064)
    print("Marked 22-set:",len(local),"exact overlap classes through 21; minimum slack zero; fixed deficit",gap)

if __name__=='__main__':run()
