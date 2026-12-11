"""Enumerate exact per-query probabilities for two accuracy-optimal tie policies."""
from fractions import Fraction as F
from math import comb
def coefficient(m, k):
    if k == 0:
        return F(sum(comb(m, w) * abs(m - 2*w) for w in range(m+1)), 2**m)
    if k % 2:
        return F(0)
    n = m + m % 2 - 2
    h = (k-2)//2
    return F((-1)**h * comb(n, n//2) * comb(n//2,h), 2**n * comb(n,2*h))

for r in range(1,5):
    m, k = 4*r+2, 2*r+2
    mask = (1 << k)-1
    signing = 0 if coefficient(m,k) > 0 else 1
    deltas = []
    aggregates = []
    for tie_sign in (1,-1):
        good = [[0]*m for _ in range(2)]
        for y in range(1 << m):
            z = y ^ signing
            score = m-2*bin(z).count("1")
            parity = (-1)**(bin(mask & y).count("1")%2)
            record = (1 if score>0 else -1) if score else tie_sign*(-1)**(z&1)*parity
            for j in range(m):
                hit = record == (-1)**((z>>j)&1)
                good[0][j] += hit
                if parity == 1:
                    good[1][j] += hit
        probs = [[F(count, (1<<m)//(h+1)) for count in row] for h,row in enumerate(good)]
        aggregates.append([sum(row)/m for row in probs])
        deltas.append(probs[1][0]-probs[0][0])
    tau = F(comb(m,m//2),1<<m)
    assert deltas[0]-deltas[1] == tau
    assert aggregates[0] == aggregates[1]
    assert aggregates[0][0] == F(1,2)+tau/2
    assert aggregates[0][1]-aggregates[0][0] == abs(coefficient(m,k))/(2*m)
    print(f'm={m} aggregate={aggregates[0][0]},{aggregates[0][1]} J=1 differences={deltas[0]},{deltas[1]} tie={tau}')
