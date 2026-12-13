"""Independent integer checks for Symmetric.tex. Run with CPython >=3.9."""
from math import comb
import json


def pop(x):
    return bin(x).count("1")


def val(x):
    return (abs(x) & -abs(x)).bit_length()-1 if x else float('inf')


def exponent(n, d):
    q, r = divmod(n,d)
    return q+pop(r)


def weighted_sum(vals):
    n = len(vals)-1
    return sum(comb(n,k)*v for k,v in enumerate(vals))


def walsh(vals):
    """Integer binomial transform grouped by character weight.
    (1-X)^m (1+X)^(n-m), evaluated against the sign vector."""
    n = len(vals)-1
    diff = list(vals)
    out = []
    for m in range(n+1):
        out.append(weighted_sum(diff))
        diff = [x-y for x,y in zip(diff,diff[1:])]
    return out


def saturation(n,d):
    q,r = divmod(n,d)
    return (r<2 or bool(q%2 and any(r in (d-2**j,d-2**j+1)
                                     for j in range(1,d.bit_length()-1))))


def fsign(w,b=0,c=0):
    return (-1)**(((w & 4)!=0) ^ (b and (w & 2)!=0) ^ (c and w%4==3))


def layer(arr):
    carries = []
    while len(arr)>1:
        x = arr.pop()
        y = arr.pop()
        z = arr.pop() if arr else 0
        carries.append((x ^ y) & (x ^ z) ^ x)
        if arr:
            arr.append(x ^ y ^ z)
        else:
            arr = [x ^ y ^ z]
    return arr[0] if arr else 0, carries


def circuit(word,n,c):
    shift = c and n%2==0
    par, group = layer([(word>>i)&1 for i in range(n)]+([1] if shift else []))
    par ^= shift
    a = len(group)
    low = sum(group)%2 ^ (shift and par)
    if c and not shift:
        group.append(par)
    _, high = layer(group)
    return par, low, sum(high)%2, a+len(high)


def full_cube(n,b,c):
    t = [fsign(pop(x),b,c) for x in range(2**n)]
    for i in range(n):
        mask = 1<<i
        for x in range(2**n):
            if x & mask:
                continue
            a,z = t[x],t[x|mask]
            t[x],t[x|mask] = a+z,a-z
    reduced = walsh([fsign(w,b,c) for w in range(n+1)])
    assert all(v == reduced[pop(x)] for x,v in enumerate(t))
    if n%4==2 and c==0:
        p = [(v>>(n//4+2))%2 for v in t]
        assert all(p[0]!=p[a] or
                   any(p[1<<i]!=p[(1<<i)^a] for i in range(n))
                   for a in range(1,2**n))


def checks():
    extra = []
    stats = dict(pure_weight_profiles=0, mixed_moments=0, quartic_profiles=0,
                 quartic_truth_tables=0, quartic_input_tests=0,
                 quartic_potential_periods_tested=0)
    for n in range(129):
        for s in range(1,8):
            d = 2**s
            q,r = divmod(n,d)
            vals = [1-2*int(bool(w&d)) for w in range(n+1)]
            e = exponent(n,d)
            g = min(map(val,walsh(vals)))
            assert g>=e and (g==e)==saturation(n,d), (n,d,g,e)
            if d==4:
                assert g==e+int(n>=8 and n%8 in [2,3] or n in [2,3])
                if g>e and n>=4:
                    extra.append(n)
            stats['pure_weight_profiles']+=1
            mixed = weighted_sum([v*int(w&r==r) for w,v in enumerate(vals)])
            assert val(mixed)==q,(n,d,mixed)
            stats['mixed_moments']+=1
        if n<4:
            continue
        for b in (0,1):
            for c in (0,1):
                k = n//2+n//4+int(c and n%4==3)
                g = min(map(val,walsh([fsign(w,b,c) for w in range(n+1)])))
                assert g>=n-k
                if n%4==3 and c:
                    assert g==n-k
                stats['quartic_profiles']+=1
                if n<=12:
                    full_cube(n,b,c)
                    stats['quartic_truth_tables']+=1
                    if n%4==2 and c==0:
                        stats['quartic_potential_periods_tested']+=2**n-1
                if n<=14:
                    for w in range(1<<n):
                        p,l,h,num = circuit(w,n,c)
                        assert (-1)**(h ^ (b&l))==fsign(pop(w),b,c) and num==k
                        assert p==pop(w)%2 and l==(pop(w)>>1)%2
                        stats['quartic_input_tests']+=1
    print(json.dumps(dict(status="PASS",n_range=[0,128],d_range=[2,4,8,16,32,64,128],
              counts=stats,pure_quartic_granularity_gap_lengths=extra,
              scope="Finite integer cross-checks. No circuit search or formal verification."),
              sort_keys=True,indent=2))


if __name__=="__main__":
    checks()
