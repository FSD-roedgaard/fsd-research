from math import comb, perm
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter

def profiles(k,q,cap=None):
    if cap is None: cap=k
    if q==1:
        if k<=cap: yield (k,)
        return
    for i in range((k+q-1)//q,min(k,cap)+1):
        for z in profiles(k-i,q-1,i):yield (i,)+z
def shift(p,i,d):
    z=list(p);z[i]+=d;return tuple(sorted(z,reverse=True))
@lru_cache(None)
def plum(p,a,b):
    if a==sum(p):
        if b==0:return max(p)
        return sum(cnt*plum(shift(p,p.index(i),1),a+1,b-1) for i,cnt in Counter(p).items())
    return sum(i*cnt*plum(shift(p,p.index(i),-1),a,b) for i,cnt in Counter(p).items() if i)
def value(p,k,a):
    return (k-F(plum(p,a,k-a),perm(sum(p),sum(p)-a)*len(p)**(k-a)))/(k-1)
