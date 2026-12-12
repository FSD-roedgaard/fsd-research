"""Exact finite checks of a frame process on Z x D_infty. Standard library.

Fixed step means exactly n independent uniform instructions, not elapsed
Poisson time. Decimal intervals are outward enclosures by integer arithmetic.
No finite calculation proves the local limit theorem.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import isqrt

I = (0, 0, 0)
R = (0, 0, 1)
A = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), R)


def mul(g, h):
    z, a, b = g
    w, c, d = h
    return z + w, a + (-1)**b * c, b ^ d


def inv(g):
    z, a, b = g
    return -z, -((-1)**b) * a, b


def conjugate(g, h):
    return mul(mul(g, h), inv(g))


def projection_counts(n):
    # Coefficients of (1+3x+x^2)^n from its logarithmic derivative.
    c = [1]
    for j in range(2*n):
        num = 3*(n-j)*c[j] + (2*n-j+1)*(c[j-1] if j else 0)
        z, rem = divmod(num, j+1)
        assert rem == 0 and z > 0
        c.append(z)
    assert c == c[::-1] and sum(c) == 5**n
    assert sum((j-n)**2*v for j,v in enumerate(c))*5 == 2*n * 5**n
    return c


for z, a, b in product(range(-2,3), range(-9,10), (0,1)):
    g = (z, a, b)
    assert mul(g,inv(g)) == mul(inv(g),g) == I
    assert conjugate(g,R) == (0,2*a,1)
    inc = Counter(mul(g,h)[1]-a for h in A)
    assert inc == {-1:1, 0:3, 1:1}
    for j in (-2,-1,0,1,2):
        assert conjugate(g,(0,j,0)) == (0,(-1)**b*j,0)
        assert conjugate(g,(j,0,0)) == (j,0,0)
print("PASS group law checks and projected increment counts 1,3,1 in each frame")

# Exhaustively enumerate words, checking both forward and inverse conjugation.
# The increments of a are iid in marginal law. They need not be independent
# of the full history of signs (a flip forces a holding increment).
for n in range(7):
    c = projection_counts(n)
    histories, forward, backward = Counter(), Counter(), Counter()
    for word in product(A,repeat=n):
        g, diff = I, []
        for h in word:
            nxt = mul(g,h)
            diff.append(nxt[1]-g[1])
            g = nxt
        histories[tuple(diff)] += 1
        forward[conjugate(g,R)] += 1
        backward[conjugate(inv(g),R)] += 1
    assert len(histories)==3**n
    assert all(count == 3**increments.count(0) for increments,count in histories.items())
    assert forward == backward == Counter({(0,2*(j-n),1):v for j,v in enumerate(c)})
    print("n=%d words=%d projected_histories=%d reflection_labels=%d" %
          (n,5**n,len(histories),len(forward)))

# A conjugation-invariant law stays fixed under every frame in the grid.
central = {(1,0,0):F(1,7), (-1,0,0):F(2,7),
           (0,1,0):F(2,7), (0,-1,0):F(2,7)}
assert sum(central.values()) == 1
for g in product(range(-2,3),range(-9,10),(0,1)):
    assert {conjugate(g,h):p for h,p in central.items()} == central
print("PASS invariant mixture on the finite conjugacy classes")

def atan_bounds(q):
    # Alternating series at 1/q, truncated after an even number of terms.
    lo = sum((F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(16)), F(0))
    return lo, lo + F(1,33*q**33)


a,b = atan_bounds(5)
c,d = atan_bounds(239)
pi_lo,pi_hi = 16*a - 4*d, 16*b - 4*c
assert F(314159,100000)<pi_lo<pi_hi<F(314160,100000)
scale = 10**8


def enclosure(x):
    q = isqrt((x.numerator*scale**2)//x.denominator)
    assert F(q*q,scale**2) <= x < F((q+1)**2,scale**2)
    return q,q+1


def decimal(q):
    return '%d.%08d' % divmod(q,scale)


def show(pair):
    return '[' + ','.join(map(decimal,pair)) + ']'


print("Scaled return power n^((k-1)/2) sum_a p_n(a)^k, certified intervals")
for k in (2,3,4):
    lo = (5/(4*pi_hi))**(k-1)/k
    hi = (5/(4*pi_lo))**(k-1)/k
    print("k=%d target %s" % (k,show((enclosure(lo)[0],enclosure(hi)[1]))))
    for n in (4,16,64,256,1024):
        coeff = projection_counts(n)
        numerator = sum(v**k for v in coeff)
        sq = F(n**(k-1)*numerator**2,5**(2*n*k))
        assert lo*(1-F(1,n))**2 <= sq <= hi*(1+F(1,n))**2
        if n==1024:
            assert hi*F(999,1000)**2 < sq < lo*F(1001,1000)**2
        print("  n=%4d  %s" % (n,show(enclosure(sq))))
print("PASS fixed-step finite checks, relative error below 1/1000 at n=1024")

# Exact retained motion for horizontal Heisenberg words.
dist=Counter({I:1})
print("Heisenberg seeds, central word counts and retained variance rate, k=4")
for length in range(1,9):
    updated=Counter()
    for (x,y,z), count in dist.items():
        for u,v in ((1,0),(-1,0),(0,1),(0,-1)):
            updated[(x+u,y+v,z+x*v)]+=count
    dist=updated
    assert sum(dist.values())==4**length
    central=sorted((z,n) for (x,y,z),n in dist.items() if (x,y)==(0,0))
    variance=sum((z*z*F(n,4**length)**4 for z,n in central), F(0))
    print(length,central,variance)
    if length<4: assert variance==0
    if length==4:
        assert central==[(-1,4),(0,28),(1,4)]
        assert variance==F(1,8388608)
