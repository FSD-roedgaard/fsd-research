"""Exact arithmetic checks for one-sided extensions and rectangular sectors.

The small linear programs are solved by a rational simplex implementation.
The returned primal and dual witnesses are checked directly without trusting
the simplex algorithm. A separate Weyl alternant calculation checks the
content bounds without using the tableau extremality proof. Standard library.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O so all certificates are checked.")


def partitions(k, d, cap=None):
    if not d:
        if k == 0:
            yield ()
        return
    if cap is None:
        cap = k
    for first in range(min(k, cap), (k + d - 1) // d - 1, -1):
        for tail in partitions(k-first, d-1, first):
            yield (first,) + tail


def branches(v):
    return product(*(range(y, x+1) for x, y in zip(v, v[1:])))


@lru_cache(None)
def dim(v):
    # Restrict repeatedly to U(d-1), even for determinant shifts.
    if any(x < y for x, y in zip(v, v[1:])):
        return 0
    if len(v) <= 1:
        return 1
    return sum(dim(b) for b in branches(v))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def tv(a, b):
    return sum(abs(x-y) for x, y in zip(a, b, strict=True)) / Q(2)


def exact_lp(w, P):
    # max t subject to t <= (w-p).y for each p, 0<=y<=1, t>=0.
    # Initially use slack variables, including zero slacks. Bland pivots.
    d, m = len(w), len(P)
    rows = [[Q(1)] + [x-y for x, y in zip(p, w)] for p in P]
    rows += [[Q(0)] + [Q(i == j) for j in range(d)] for i in range(d)]
    for i, row in enumerate(rows):
        row.extend(Q(i == j) for j in range(m+d))
        row.append(Q(i >= m))
    obj = [Q(-1)] + [Q(0)]*(len(rows[0])-1)
    basis = [d+1+i for i in range(m+d)]
    while any(v < 0 for v in obj[:-1]):
        j = next(j for j, v in enumerate(obj[:-1]) if v < 0)
        i = min((i for i, a in enumerate(rows) if a[j] > 0),
                key=lambda i: (rows[i][-1] / rows[i][j], basis[i]))
        basis[i] = j
        a = rows[i]
        a[:] = [x/a[j] for x in a]
        for b in rows+[obj]:
            if b is not a and b[j]:
                b[:] = [u-b[j]*v for u, v in zip(b, a)]
    sol = dict(zip(basis, (a[-1] for a in rows)))
    y = tuple(sol.get(i+1, Q(0)) for i in range(d))
    coeff = obj[d+1:d+1+m]
    # At zero optimum, dual multipliers might only sum to >=1.
    assert min(coeff) >= 0 and sum(coeff) >= 1
    coeff = [x/sum(coeff) for x in coeff]
    u = tuple(dot(coeff, col) for col in zip(*P))
    upper = tv(w, u)
    lower = dot(w, y)-max(dot(p, y) for p in P)
    assert sum(coeff) == 1 and min(y) >= 0 and max(y) <= 1
    assert upper == lower == obj[-1]
    return upper


def sector(v):
    d, k = len(v), sum(v)
    n = [x+d-i-1 for i, x in enumerate(v)]
    den = [prod(x-y for y in n if x != y) for x in n]
    w, ranks = [], []
    for i, x in enumerate(n):
        part = v[:i]+(v[i]-1,)+v[i+1:]
        rank = dim(part)
        assert rank == Q(dim(v)*prod(x-y-1 for y in n if y != x), den[i])
        ranks.append(rank)
        w.append(Q(x*rank, k*dim(v)))
    assert min(w) >= 0 and sum(w) == 1 and sum(ranks) == d*dim(v)
    # The stabilizer blocks must reproduce the mixed product and have
    # first moment equal to occupation k-|b| of the last mode.
    P = []
    traces = [Q(0)]*d
    for b in branches(v):
        zeros = [u+d-j-1 for j, u in enumerate(b)]
        p = tuple(Q(prod(x-y for y in zeros), den[i]) for i,x in enumerate(n))
        assert min(p) >= 0 and sum(p) == 1 and dot(p, n) == k-sum(b)
        for i, x in enumerate(p):
            traces[i] += x*dim(b)
        P.append(p)
    assert [d*t for t in traces] == ranks
    val = exact_lp(w, P)
    # Use the tied weights through their block sums.
    a = [x+d-1-2*i for i,x in enumerate(v)]
    loss = sum(max(0, -sum(c for c, x in zip(a, v) if x == row))
               for row in set(v))
    assert val <= Q(loss,k+loss)
    return val,len(P)


@lru_cache(None)
def weights(v):
    if len(v) == 1:
        return Counter({v: 1})
    counts = Counter()
    for b in branches(v):
        last = sum(v)-sum(b)
        for a, count in weights(b).items():
            counts[a+(last,)] += count
    return counts


def tensor(v, u):
    # Multiply the character of v by the alternating numerator of u.
    # A monomial with tied exponents vanishes on antisymmetrization.
    d = len(v)
    result = Counter()
    for beta, n in weights(v).items():
        a = [x+y+d-1-i for i,(x,y) in enumerate(zip(u,beta))]
        if len(set(a)) < d:
            continue
        sign = (-1)**sum(x<y for i,x in enumerate(a) for y in a[i+1:])
        total = tuple(x-d+1+i for i,x in enumerate(sorted(a, reverse=True)))
        result[total] += n*sign
    assert min(result.values()) >= 0
    assert sum(dim(x)*n for x,n in result.items()) == dim(v)*dim(u)
    return +result


def content(v):
    return sum(x*(x-1-2*i)//2 for i,x in enumerate(v))


def rectangular():
    triples = cases = pairs = 0
    for d in range(2,6):
        for r,m in product(range(1,d),range(1,4)):
            s = d-r
            v = (m,)*r+(0,)*s
            p = Q(s*m,d*(m+r))
            q = (1-p)/(p*((m+r)**2-1))
            # Add two fundamental factors, explicitly counting the two
            # paths. Both must be below the original rectangle to attain
            # the lower bound -2r on the sum of the two cross terms.
            u = (1,)+(0,)*(d-1)
            first = tensor(v,u)
            low = next(x for x in first if content(x)-content(v)==-r)
            assert dim(low) == p*d*dim(v)
            rank = sum(dim(x)*t for x,t in tensor(low,u).items() if x[0]==m)
            assert rank == dim(v)*d*d*p*p*(1-q)
            assert (rank > 0) == (m*s >= 2)
            pairs += 1
            for k in sorted(set(range(1,8)) | {m*s, m*s+1}):
                values = []
                for nu in partitions(k,d):
                    for mu in tensor(v,nu):
                        val = content(mu)-content(v)-content(nu)
                        values.append(val)
                        if k == m*s and val == -r*k:
                            assert nu == (m,)*s+(0,)*r and mu == (m,)*d
                        triples += 1
                assert min(values) == -r*min(k,m*s)
                assert max(values) == m*k
                cases += 1
    print("Rectangles: %d triples, %d extrema pairs, %d pair ranks." %
          (triples,cases,pairs))


def main():
    rectangular()
    lp_count = rows = divisible = other = 0
    print("d k  lower  exact  upper  one maximizing partition")
    for d in range(2,7):
        for k in range(1,11):
            data = []
            for v in partitions(k,d):
                val,count = sector(v)
                lp_count += 1
                rows += count
                data.append((val,v))
            optimum, shape = max(data)
            s = min(k,d//2)
            r = d-s
            lower = Q(r,r+(k+s-1)//s)
            upper = Q(r*s,k+r*s)
            assert lower <= optimum <= upper
            if k % s == 0:
                assert optimum == upper == lower
                divisible += 1
            else:
                other += 1
            print(d,k,lower,optimum,upper,tuple(x for x in shape if x))
    print("Exact primal-dual LP checks: %d sectors, %d interlacings." %
          (lp_count,rows))
    print("Extension levels: %d divisible, %d nondivisible." % (divisible,other))
    print("PASS. Finite rational checks only.")


if __name__ == "__main__":
    main()
