"""Exact finite checks for growth in a 1+1 dimensional causal diamond.

Run with CPython 3.12 and its standard library. No draws or floating point.
Rescale the two null coordinates to the open unit square. For n uniform
points, sort their first coordinates. The second-coordinate ranks form a
uniform permutation p. We index both sets of ranks from zero. For an
m-prefix I of a linear extension define
    B_m = m - max_{i in I} |down(i)|,
where down(i) includes i. The entire principal ideal is already in I.

We compare two histories with the same random endpoint. U first fixes p,
then chooses a uniformly random linear extension of p. R sorts the actual
points by max(x,y). This is coordinate-dependent and does not choose a
uniform linear extension. These are finite checks, not a proof of a limit.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial

N_U, N_R = 8, 8
BOUND = 1  # joint event B_j <= BOUND for every j=1,...,n


def fresh(m):
    """The rank of p[i] among p[:i+1] equals |down(i)|.

    Successively inserting the next rank gives a bijection between
    permutations and arbitrary choices of ranks in {1,...,i+1}.
    For fresh samples these ranks are independent uniform, so all are
    at most k with probability k! k^(m-k)/m!, 0 <= k <= m.
    """
    def tail(b):
        k = m - b
        return F(factorial(k)*k**b, factorial(m))
    return [tail(b)-tail(b+1) for b in range(m)]


def off(m):
    return m*(m-1)//2


def hist(order, ideals):
    """Code one history. Index off(m)+b represents B_m=b."""
    v = [0]*off(len(order)+1)
    h = 0
    good = True
    for m,i in enumerate(order,1):
        h = max(h,ideals[i])
        v[off(m)+m-h] += 1
        good &= m-h <= BOUND
    return v, int(good)


def uniform_counts(p, ideals, previous):
    """Return extension count, B histograms and joint good count.

    A possible last event is exactly a right-to-left maximum of p.
    Removing it and compressing the y ranks leaves a permutation q.
    Append the event to any extension of q. This is a bijection from
    the disjoint union over last events, including different events
    yielding identical q. Earlier B values are unchanged, while B_n
    depends only on p. Under U the backward transition for each such
    event has probability e(q)/e(p), not 1/(number of maxima).
    """
    n = len(p)
    e = good = 0
    row = [0]*off(n+1)
    top = -1
    for i in range(n-1,-1,-1):
        if p[i] > top:
            top = p[i]
            q = tuple(y-(y>top) for y in p[:i]+p[i+1:])
            d,r,g = previous[q]
            e += d
            good += g
            for j,z in enumerate(r):
                row[j] += z
    b = n-max(ideals)
    row[off(n)+b] = e
    return e,row,good if b <= BOUND else 0


def radial_counts(p, ideals, shapes):
    """Sum over the binomial(2n,n) equiprobable coordinate interleavings.

    A grid path from (0,0) to (n,n) reveals the global order of the x
    and y coordinates. At (s,t), exactly i<s with p[i]<t have arrived.
    If the incoming edge increases that cardinality to m then the path
    through that edge contributes exactly one m-prefix: its multiplicity
    is the unrestricted number of paths to the predecessor times the
    number from (s,t) to (n,n). Add that weight to the histogram of
    standardized prefix permutations. For the joint event propagate
    prefix counts from both predecessors, killing vertices with B_m
    above threshold. Checks at unchanged sets do not alter survival.
    """
    n = len(p)
    ok = [[0]*(n+1) for _ in range(n+1)]
    ok[0][0] = 1
    row = [0]*off(n+1)
    inv = [p.index(t) for t in range(n)]
    for s in range(n+1):
        for t in range(n+1):
            if s+t == 0:
                continue
            a = [i for i in range(s) if p[i]<t]
            m = len(a)
            b = m-max((ideals[i] for i in a),default=0)
            if b <= BOUND:
                ok[s][t] = ((ok[s-1][t] if s else 0)
                            +(ok[s][t-1] if t else 0))
            xedge = s and p[s-1]<t
            yedge = t and inv[t-1]<s
            if not (xedge or yedge):
                continue
            ways = ((comb(s+t-1,t) if xedge else 0)
                    +(comb(s+t-1,s) if yedge else 0))
            ways *= comb(2*n-s-t,n-s)
            row[off(m)+b] += ways
            r = sorted(p[i] for i in a)
            shapes[m][tuple(r.index(p[i]) for i in a)] += ways
    return comb(2*n,n),row,ok[n][n]


def brute(p,ideals,radial):
    """Independent enumeration of histories at small n."""
    n = len(p)
    def orders():
        if radial:
            for xs in combinations(range(2*n),n):
                ys = [j for j in range(2*n) if j not in xs]
                yield sorted(range(n),key=lambda i:max(xs[i],ys[p[i]]))
        else:
            edges = [(i,j) for j in range(n) for i in range(j) if p[i]<p[j]]
            for word in permutations(range(n)):
                if all(word.index(i)<word.index(j) for i,j in edges):
                    yield word
    row = [0]*off(n+1)
    e = good = 0
    for order in orders():
        r,g = hist(order,ideals)
        e += 1
        good += g
        for j,z in enumerate(r):
            row[j] += z
    return e,row,good


def tv(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))/2


def show(x):
    """Exact if short, otherwise outward bracket of width 10^-9."""
    if len(str(x)) <= 25:
        return str(x)
    k = x.numerator*10**9//x.denominator
    return '[%d,%d]/10^9' % (k,k+1)


def main():
    previous = {(): (1,[],1)}
    print('U = uniform extension conditional on p. R = order by max(x,y).')
    print('G = all B_j <= 1. TV is for the single prefix statistic B_m.')
    print('No history weights in the initial uniform permutation law.')
    for n in range(1,N_U+1):
        current = {}
        groups = {}
        rad = [0]*(off(n+1)+1)
        shapes = [Counter() for _ in range(n+1)]
        for p in permutations(range(n)):
            ideals = [1+sum(z<y for z in p[:i]) for i,y in enumerate(p)]
            ans = e,row,g = uniform_counts(p,ideals,previous)
            if n <= 5:
                assert ans == brute(p,ideals,False)
            if n < N_U:
                current[p] = ans
            if e not in groups:
                groups[e] = [0]*len(rad)
            for j,z in enumerate(row+[g]):
                groups[e][j] += z
            if n <= N_R:
                answer = _,r,l = radial_counts(p,ideals,shapes)
                if n <= 4:
                    assert answer == brute(p,ideals,True)
                for j,z in enumerate(r+[l]):
                    rad[j] += z
        previous = current
        # Each permutation gets mass 1/n!, irrespective of its number
        # of extensions. Sum integer numerators within e strata first.
        u = [sum(F(r[j],e) for e,r in groups.items())/factorial(n)
             for j in range(len(rad))]
        pairs = sum(sum(r[off(n):off(n+1)]) for r in groups.values())
        gpairs = sum(r[-1] for r in groups.values())
        paths = factorial(n)*comb(2*n,n)
        print('n=%d  permutations=%d  extension pairs=%d  good pairs=%d'
              % (n,factorial(n),pairs,gpairs))
        print('  P_U(G)='+show(u[-1])+
              ('  P_R(G)='+show(F(rad[-1],paths)) if n<=N_R else ''))
        for m in range(1,n+1):
            i,j = off(m),off(m+1)
            f = fresh(m)
            assert sum(u[i:j]) == sum(f) == 1
            if n <= N_R:
                assert len(shapes[m]) == factorial(m)
                assert set(shapes[m].values()) == {paths//factorial(m)}
                assert [F(x,paths) for x in rad[i:j]] == f
            gap = tv(u[i:j],f)
            if m == n or m == 1:
                assert gap == 0
            if m in (n//2,n-1) and 1<m<n:
                print('  m=%d  TV(U,fresh)=%s  P_U(B_m=0)=%s  fresh=%s' %
                      (m,show(gap),show(u[i]),f[0]))
            if (n,m) == (3,2):
                assert gap == F(1,18)
    print('PASS U recurrence vs brute n<=5, R grid vs brute n<=4')
    print('PASS U endpoints n<=8 and all R prefix permutation laws n<=8')
    print('Counts of pairs are diagnostics only. P_U(G) is not good pairs/all pairs.')


if __name__ == '__main__':
    main()
