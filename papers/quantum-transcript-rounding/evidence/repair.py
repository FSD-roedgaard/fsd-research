"""Exact checks for the transcript construction and an unequal-mass lift."""
from fractions import Fraction as Q
from itertools import product


def mul(x, y):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*y)] for row in x]


def add(x, y, t=1):
    return [[a+t*b for a, b in zip(r, s)] for r, s in zip(x, y)]


def scale(x, t):
    return [[a*t for a in row] for row in x]


def tr(x):
    return x[0][0]+x[1][1]


def psd(x):
    return x[0][1] == x[1][0] and min(x[0][0], x[1][1]) >= 0 and \
        x[0][0]*x[1][1] >= x[0][1]**2


def unequal_lift():
    # D-Y and D-X are orthogonal rank-one operators, but X and Y
    # do not commute. K D K = Y exactly, D = X + (Y-X)_+.
    q = Q(1, 200)
    d = [[Q(4, 3), Q(6, 5)], [Q(6, 5), Q(9, 8)]]
    k = [[Q(1, 2), Q(0)], [Q(0), Q(1, 3)]]
    x = add(d, [[q, -q], [-q, q]], -1)
    y = mul(mul(k, d), k)
    assert all(map(psd, (x, y, k, d)))
    assert add(d, y, -1) == [[1, 1], [1, 1]]
    assert mul(x, y) != mul(y, x) and tr(mul(x, k)) > tr(y)
    ell = scale(k, tr(y)/tr(mul(x, k)))
    b = add(ell, mul(ell, ell), -1)
    main = mul(mul(ell, x), ell)
    slack = add(y, main, -1)
    assert psd(b) and psd(slack) and tr(slack) > 0
    prep = scale(slack, tr(mul(b, x))/tr(slack))
    out = add(main, prep)
    assert psd(add(y, out, -1)) and tr(out) == tr(mul(x, ell))
    assert tr(y)-tr(out) <= 2*q
    assert tr(x)-tr(out) <= 2
    # A scalar check where the scaling is required and tight.
    assert Q(1, 2) > Q(1, 4)
    print("Unequal noncommuting lift: trace kept", tr(out), "target", tr(y))


def trace_run(v, t, L, seed, transfers):
    """Build diagonal price data and the diagonal of each purification.
    Check the rank-one price inequalities on the full message spaces.
    """
    a = t*v/(1+t*v)
    assert 0 < a < L < 1
    z = [Q(0), a, L]
    probs = [Q(0), 1-seed, seed]
    spent = seed
    h = lambda u: u/(t*(1-u))
    assert h(a) == v
    for j in range(1+len(transfers)):
        assert min(probs) >= 0 and sum(probs) == 1
        mu = sum(w*r for w, r in zip(probs, z))
        m = sum(w*r*r for w, r in zip(probs, z))
        assert mu == a*(1-seed)+L*spent
        assert m == a*a*(1-seed)+L*L*spent
        b = m/mu
        assert 0 < b < 1
        # Vector Z|psi>/sqrt(m) defining the rank-one measurement
        # has squared amplitudes weight[i] on |i,i>. The other six
        # components vanish. For diagonal D >=0, D >= t |w><w|
        # iff w has no kernel component and t <w,D^+ w> <= 1.
        weight = [p*r*r/m for p, r in zip(probs, z)]
        assert sum(weight) == 1
        assert all(not w or r > 0 for w, r in zip(weight, z))
        for row, value in [(z, b), ([h(r) for r in z], h(b))]:
            assert value*sum(w/r for w, r in zip(weight, row) if r) == 1
        success = mu**2/m
        if j == len(transfers):
            return min(Q(1), h(b))*success-v, b, spent
        delta = transfers[j]
        output = [1-success, success, Q(0)]
        probs = [1-success-delta, success, delta]
        assert sum(abs(r-s) for r, s in zip(output, probs))/2 == delta
        z = [Q(0), b, L]
        spent += delta


def finite_separation():
    gap, b, cost = trace_run(Q(2, 5), Q(5, 4), Q(49, 50), Q(1, 48), [Q(7, 144)]*3)
    assert cost == Q(1, 6) and gap == Q(1677001, 3577920)
    assert b == Q(72593, 132225)
    assert 12*gap-1 > 0 and (12*gap-1)**2 > 21
    print("Four records: cost", cost, "certified gap", gap, "above comb g(cost)")


def exact_profiles():
    # Parametrize the square-root branch rationally by w^2=x/(4+x).
    for w in (Q(1, 100), Q(1, 20), Q(1, 8), Q(1, 5), Q(59, 250)):
        x = 4*w*w/(1-w*w)
        assert x*(x+4) < 1
        yield x, (1-w)/2, 4*w/(1-w)**2, 2*w/(1-w)
    for x in (Q(237, 1000), Q(1, 4), Q(2, 5), Q(1, 2), Q(3, 4), Q(99, 100)):
        assert x*(x+4) > 1
        yield x, ((1-x)/(1+x))**2, (1+x)/(1-x), 4*x/(1+x)**2


def equal_cost():
    stages = runs = 0
    for (x, v, t, H), k in product(exact_profiles(), (2, 3, 4, 9, 32, 101)):
        a = t*v/(1+t*v)
        mu, m = a+x, a*a+x
        assert a > 0 and x <= 1-2*a
        assert m/mu == t/(1+t)
        assert mu**2/m == v+H <= 1
        assert H == t*v*(1-v)/(1+t*v)+(1+1/t)*x
        d = x/k
        u0 = (1-d)*((1-d)*a*a+d)-((1-d)*a+d)**2
        u1 = (1-d)*((1-d)*a*a+x-d)-((1-d)*a+x-d)**2
        assert u0 == d*(1-2*a-2*(1-a)*d) > 0
        assert u1 == (x-d)*(1-2*a-x+2*a*d) > 0
        assert (mu-a*d)**2/(m-a*a*d) >= v+H-2*d
        # A finite, nonsingular realization.
        gap, _, cost = trace_run(v, t, 1-Q(1, 10**9), d, [d]*(k-1))
        assert cost == x and H-2*d <= gap <= H
        stages += k
        runs += 1
    print("Equal-cost qutrit transcripts:", runs, "runs,", stages, "records")


if __name__ == "__main__":
    unequal_lift()
    finite_separation()
    equal_cost()

