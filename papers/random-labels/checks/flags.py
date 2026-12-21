"""Exact finite checks for the flagged repeated-marginal experiment (Python >=3.9)."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Do not disable assertions")


def matrix(n, fun):
    return [[fun(i, j) for j in range(n)] for i in range(n)]


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def mixture(vectors):
    return matrix(len(vectors[0]), lambda i, j: sum(
        F(v[i]*v[j], sum(x*x for x in v)*len(vectors)) for v in vectors))


singlet = mixture([[0, 1, -1, 0]])
u = F(3, 4)
P, Q = [matrix(8, lambda i, j: singlet[i//4*2 + i//b % 2][j//4*2 + j//b % 2] *
               (i//(3-b) % 2 == j//(3-b) % 2)) for b in [2, 1]]
assert mul(P, Q) != mul(Q, P)
assert mul(mul(P, Q), P) == matrix(8, lambda i, j: P[i][j]/4)
v = [0, 1, 1, 0, -2, 0, 0, 0]
w = [0, 1, 1, 0, 1, 0, 0, 0]
e = [1]+[0]*7
for y, omega in [(u, mixture([v, v[::-1]])), (0, mixture([e, e[::-1], w, w[::-1]]))]:
    target = matrix(4, lambda i, j: y*singlet[i][j] + (1-y)*((i == j)-singlet[i][j])/3)
    for b in [1, 2]:
        def ix(i, a):
            return (i//2)*4 + (i % 2)*b + a*(3-b)
        assert target == matrix(4, lambda i,j: sum(omega[ix(i,a)][ix(j,a)] for a in [0,1]))
print("PASS two explicit endpoint mixtures, four marginals, noncommutativity and compression")


def H(j, y, cap):
    t = 2*y/cap-1
    a, b = F(1), t
    for _ in range(j):
        a, b = b, 2*t*b-a
    return (1+a)/2


def interpolants(j, cap, star):
    nodes = [cap*z for z in [[1], [1,0], [1,F(1,2),0], [1,F(3,4),F(1,4),0]][j]]
    ell = [prod((star-a)/(z-a) for a in nodes if a != z) for z in nodes]
    A = H(j, star, cap)
    yes = {z:t/A for z,t in zip(nodes,ell) if t > 0}
    no = {z:-t/A for z,t in zip(nodes,ell) if t < 0}
    no[star] = 1/A
    for p in [yes, no]:
        assert sum(p.values()) == 1 and min(p.values()) >= 0
    def prob(p, t, b, flip):
        return sum(m*(flip+(1-2*flip)*z)**b*(1-flip-(1-2*flip)*z)**(t-b)
                   for z,m in p.items())
    for flip in [F(0),F(1,5),F(3,4)]:
        for t in range(j+1):
            for b in range(t+1):
                assert prob(yes,t,b,flip) == prob(no,t,b,flip)
        assert prob(yes,j+1,j+1,flip) != prob(no,j+1,j+1,flip)
    return sum(m*max(0,z-cap) for z,m in no.items())


for cap in [F(a,12) for a in range(1,12)]:
    for j in range(4):
        star = min(F(1), 3*cap/2) if j == 2 else F(1)
        val = interpolants(j,cap,star)
        assert val == (star-cap)/H(j,star,cap)
        if cap == u and j <= 2:
            assert val == [F(1,4),F(3,16),F(9,100)][j]
        if j <= 2:
            for m in range(301):
                y = F(m,300)
                assert val*H(j,y,cap) >= max(0,y-cap)
                if y <= cap:
                    assert H(j,y,cap) <= 1
print("PASS 44 interpolation pairs, three readouts, ordered pattern probabilities through matched degree")
print("PASS degrees 0-2, 11 caps x 301 rational scores per degree; u=3/4 thresholds 1/4,3/16,9/100")


def bounded_words(D, n, q):
    # Enumerate occupancies by allocating ordered slots to each label successively.
    a = [1]+[0]*n
    for _ in range(D):
        a = [sum(comb(t,k)*a[t-k] for k in range(min(t+1,q))) for t in range(n+1)]
    return a[n]


for D,n,q in product(range(1,6), range(1,7), range(2,5)):
    count = sum(all(x.count(z)<q for z in set(x)) for x in product(range(D),repeat=n))
    assert count == bounded_words(D,n,q)
    assert F(count,D**n) >= 1-F(comb(n,q),D**(q-1))
print("PASS 90 exact no-collision counts against word enumeration and union bound")


# A deliberately changed flag law: enumerate all joint compatible two-flag score histograms.
def tv(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))/2


def candidates(N):
    for a in range(N+1):
        for b in range(int(u*a)+1):
            for c in range(int(u*(N-a))+1):
                yield [F(t,N) for t in [b,a-b,c,N-a-c]]


cand = list(candidates(16))
for i,j in product(range(9),repeat=2):
    target = [F(t,16) for t in [i,8-i,j,8-j]]
    assert min(tv(target,z) for z in cand) == F(max(i-6,0)+max(j-6,0),16)
print("PASS two free flag masses, 81 targets against",len(cand),"compatible histograms")
