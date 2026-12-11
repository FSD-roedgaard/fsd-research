"""Dimension-free robustness through size 15 is impossible."""
from fractions import Fraction as F
from math import comb, prod

def sampled(sizes, k):
    return [(i, j, k-i-j, comb(sizes[0], i)*comb(sizes[1], j)*comb(sizes[2], k-i-j))
            for i in range(min(sizes[0], k)+1)
            for j in range(min(sizes[1], k-i)+1) if k-i-j <= sizes[2]]

def iid(k):
    return [(i, j, k-i-j, comb(k, i)*comb(k-i, j))
            for i in range(k+1) for j in range(k-i+1)]

def score(p, k, a):
    w = sum((k-max(i+x, j+y, t+z))*v*u
            for i, j, t, v in sampled(p,a) for x, y, z, u in iid(k-a))
    return F(w, (k-1)*comb(sum(p),a)*3**(k-a))

weights = [F(1232,9963), F(14357,16605), F(584,49815)]
profiles = [(7,5,4), (8,4,4), (9,4,3)]
r = F(44,81)
assert sum(weights) == 1 and min(weights)>0
def z(k,a):
    return sum(w*score(p,k,a) for p,w in zip(profiles,weights))
checks = [(k,a,z(k,a)-r) for k in range(2,16) for a in range(k+1)]
assert min(v for k,a,v in checks)==0
slack = z(16,16)-r
assert slack<0
print('Positive rational weights:', *(str(w) for w in weights))
print('Through size fifteen:',len(checks),'overlap classes; minimum slack vs 44/81 equals zero')
print('Equality occurs at:', [(k,a) for k,a,v in checks if v==0])
print('Marked 16-set reciprocal score:',z(16,16),'difference vs 44/81:',slack)
