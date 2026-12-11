"""Exact small-instance controls for the capped common-fiber bound and tensor proof."""
import json
from fractions import Fraction as F
from itertools import product
from math import comb

population = getattr(int, "bit_count", lambda n: bin(n).count("1"))


def capped_sum(n,k):
    terms=[F(comb(n,i),2**n)*min(F(1),F(2)**(2*k-i)) for i in range(n+1)]
    return sum(terms)


def truth_table(n,truth):
    return sum(int(truth(x))<<x for x in range(2**n))


def exact_two_product_helpers():
    n=4
    coords=[truth_table(n,lambda x,j=j:(x>>j)&1) for j in range(n)]
    aff={0,65535}
    for bit in coords:
        aff|={v^bit for v in aff}
    # For k=0 every raw specialization is affine. Compare optimized joint
    # success over all three nonconstant masks and all independent affine choices.
    q=[coords[0]&coords[1],coords[2]&coords[3]]
    signs=[[u^target for u in aff] for target in [q[0],q[1],q[0]^q[1]]]
    hist=[0]*17
    for a,b,c in product(*signs):
        hits=16-population(a|b|c)
        hist[hits]+=1
    cap=capped_sum(2,0)
    assert F(max(i for i,num in enumerate(hist) if num),16)<=cap
    return dict(independent_decoders=sum(hist),joint_histogram=hist,capped_upper=str(cap))


def dual_controls():
    checks=0
    for m in range(1,33):
        for k in range(m+1):
            cap=capped_sum(m,k)
            for j in range(8,17):
                q=F(j,16)
                assert cap*q**(2*k)<=((1+q)/2)**m
                checks+=1
    return checks


def norm_controls():
    # At p=2 the exact single-coordinate norm is 3/2. Check every indicator
    # and all nonnegative one-coordinate vectors with entries from {0,1,2,3}.
    scalars=0
    for a,b,c,d in product(range(4),repeat=4):
        bil=2*a*c+a*d+b*c+2*b*d
        assert bil**2<=9*(a*a+b*b)*(c*c+d*d)
        scalars+=1
    tested=0
    for n in range(1,5):
        size=2**n
        state=[0]*(1<<size)
        for s in range(1,1<<size):
            i=(s&-s).bit_length()-1
            old=s^(1<<i)
            cross=sum(1<<(n-population(i^j)) for j in range(size) if (old>>j)&1)
            state[s]=state[old]+2*cross+2**n
            assert state[s]<=3**n*population(s)
            tested+=1
    return dict(tensor_indicators=tested,all_scalar_pairs=scalars)


def stationary_checks():
    from math import log, log2
    count=0
    def h2(s):
        return -s*log2(s)-(1-s)*log2(1-s)
    for gamma in [F(1,10),F(1,3),F(1,2),F(4,5)]:
        prev=1
        for numerator in range(1,101):
            x=F(numerator,101)
            z=1+2*gamma*x+x*x
            t=gamma*x/z
            s=(gamma*x+x*x)/z
            assert (1/gamma**2-1)*t*t+t==s*(1-s)
            assert (gamma+x)/(1+gamma*x)*x==s/(1-s)
            p=1+log((gamma+x)/(1+gamma*x))/log(x)
            assert p>prev
            prev=p
            opt=float(z)/(1+float(x)**p)**(2/p)
            for j in range(129):
                y=j/128
                assert (1+2*float(gamma)*y+y*y)/(1+y**p)**(2/p)<=opt+4e-14
            dual=(2-2/p)*h2(float(s))-log2(opt)
            sphere=h2(float(s))-float(s)*h2(float(t/s))-(1-float(s))*h2(float(t/(1-s)))-2*float(t)*log2(gamma)
            assert abs(dual-sphere)<2e-14
            count+=1
    return dict(exact_saddle_identities=count,grid_comparisons=129*count)


def length_controls():
    """Stress field-power transitions and the direct/lift threshold using integers."""
    counts = {"direct": 0, "lifted": 0}
    largest_bits = 0
    for k in [*range(2, 31), 64, 257, 1024, 10007]:
        h = (k + 1)**2
        centers = [2*k, 4*h*h]
        centers.extend(h * (1 << exponent) for exponent in [
            h.bit_length(), h.bit_length()+1, 32, 101, 512, 2048])
        lengths = {center + shift for center in centers for shift in [-2, -1, 0, 1, 2]}
        for m in sorted(length for length in lengths if length >= 2*k):
            if m < 4*h*h:
                n, q = m, 1
                counts["direct"] += 1
            else:
                q = 1 << ((m // h).bit_length() - 1)
                n = m // q - k
                assert n + k <= q and (n+k)*q <= m
                counts["lifted"] += 1
            assert k < n and min(m,k*k) <= n and n+1 <= (k+1)**8
            assert m*(k+1) <= n*q*(k+1)+m and n*q <= m
            largest_bits = max(largest_bits, m.bit_length())
    return {**counts, "largest_length_bit_count": largest_bits}


if __name__=='__main__':
    print(json.dumps(dict(capped=exact_two_product_helpers(),dual_count=dual_controls(),
        norm=norm_controls(),lengths=length_controls(),stationary=stationary_checks(),finite=[dict(m=m,k=k,cap=str(capped_sum(m,k)))
            for m,k in [(12,1),(24,4),(48,11),(96,20)]]),indent=2,sort_keys=True))
