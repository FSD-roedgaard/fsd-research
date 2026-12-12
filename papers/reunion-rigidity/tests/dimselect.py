"""Endpoint reunion diagnostics. Python 3.9+, standard library, no random draws.

The walk on Z^2 is a product of two independent unit-rate walks.
In each coordinate use X=Pois(u/2)-Pois(u/2) at time u.
Truncate each Poisson at 1024. For lambda <= 256 the lost probability
per Poisson is <= (e/4)^1024 by Chernoff. The Cauchy row is exact
before truncating the discrepancy sum at |k|<=2000 n. See manuscript.
All computations of the rows use ordinary floating point (not intervals).
"""
from fractions import Fraction
from math import exp, pi, fsum


def sym_sum(seq):
    return 2 * fsum(seq) - seq[0]


def walk(u):
    lam = u / 2
    assert lam <= 256
    pois = [exp(-lam)]
    for k in range(1, 1025):
        pois.append(pois[-1] * lam / k)
    p = [fsum(x*y for x, y in zip(pois, pois[k:])) for k in range(len(pois))]
    assert abs(sym_sum(p)-1) < 1e-12
    return p


def plane(p, q):
    # p and q are nonnegative half-rows of each factor. Square the
    # one-coordinate collision probabilities for the product process.
    pair_p = sym_sum([x*x for x in p])
    pair_q = sym_sum([x*x for x in q])
    triple = sym_sum([x*y*y for x, y in zip(p, q)])
    four = sym_sum([y**4 for y in q])
    return (pair_p**2 - 2*(triple/pair_q)**2 + (four/pair_q**2)**2)/p[0]**2


def cauchy(u, k):
    return u * (1 - (-1)**k * exp(-pi*u)) / (pi*(u*u+k*k))


def cauchy_defect(n):
    a = cauchy(n, 0)
    d = cauchy(4*n, 0)
    def term(k):
        return (cauchy(n, k)-cauchy(2*n, k)**2/d)**2/a
    return term(0) + 2*fsum(term(k) for k in range(1, 2000*n+1))


def main():
    # Integral of (1/(1+x^2)-16/(4+x^2)^2)^2 against dx/pi.
    # Pure terms by the integral-power recurrence. Mixed by differentiating
    # 1/(b(1+b)) at b=2 in the second denominator.
    def J(m, b):
        value = Fraction(1, b)
        for j in range(2, m+1):
            value *= Fraction(2*j-3, (2*j-2)*b*b)
        return value
    b = 2
    cross = 16*Fraction(1+2*b, 2*b**3*(1+b)**2)
    limit = J(2, 1) - 2*cross + 256*J(4, 2)
    assert limit == Fraction(1, 72)
    print("Cauchy defect limit =", limit)
    print("  n   ratio_plane    ratio_jump     E_plane     E_b=1.5      E_jump")
    for n in (2, 8, 32, 128):
        p, q, r = [walk(s*n) for s in (1, 2, 1.5)]
        ratio_p = (p[0]/q[0])**2
        ratio_j = cauchy(n, 0) / cauchy(2*n, 0)
        E, mismatch, jump = plane(p, q), plane(p, r), cauchy_defect(n)
        print(f"{n:3}   {ratio_p:.8f}     {ratio_j:.8f}    {E:.4e}  {mismatch:.4e}   {jump:.8f}")
    assert abs(jump-float(limit)) < 1e-8 and E < 1e-5 and mismatch > 0.01


if __name__ == "__main__":
    main()
# Classical nonisomorphic walk-regular factors in Appendix B.
from itertools import product, combinations
V=list(product(range(4),repeat=2))
S={(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)}
for rook in (True,False):
    def adjacent(x,y):
        if rook: return x!=y and (x[0]==y[0] or x[1]==y[1])
        return ((x[0]-y[0])%4,(x[1]-y[1])%4) in S
    N={x:{y for y in V if adjacent(x,y)} for x in V}
    assert all(len(N[x]&N[y])==(2+4*(x==y)) for x in V for y in V)
    triangles=sum(all(adjacent(a,b) for a,b in combinations(w,2))
                  for w in combinations(N[(0,0)],3))
    assert triangles==(2 if rook else 0)
    assert all(len(N[(0,0)]&N[x])==2 for x in N[(0,0)])
    print("rook" if rook else "Shrikhande","A^2=4I+2J, triangles in neighborhood",triangles)
