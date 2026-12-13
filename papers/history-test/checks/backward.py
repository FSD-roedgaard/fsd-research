"""Exact reverse path calculation on all natural orders through six events.
No use of real logarithms. Counting by paths is compared with the sharper
product bound (the proof with masks also follows)."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations

def orders(n):
    if not n:
        yield ()
        return
    for p in orders(n-1):
        for subset in range(1 << (n-1)):
            # an incoming edge from i requires the entire past of i
            if all(not (subset >> i & 1) or not (mask & ~subset)
                   for i,mask in enumerate(p)):
                yield p+(subset,)

def checks(p):
    n=len(p)
    @lru_cache(None)
    def maximal(mask):
        return tuple(i for i in range(n) if mask>>i&1 and
                     all(not(mask>>j&1 and p[j]>>i&1) for j in range(n)))
    @lru_cache(None)
    def trace(mask):
        if not mask: return Counter({(1, ()):1})
        choices=maximal(mask)
        a=Counter()
        for i in choices:
            for (b,s),count in trace(mask^(1<<i)).items():
                a[b*len(choices),tuple(sorted(s+(len(choices),)))]+=count
        return a
    a=trace((1<<n)-1)
    # Independently use the forward definition to compute extensions.
    cnt=sum(all(not(p[i]>>j&1) for k,i in enumerate(s) for j in s[k+1:])
            for s in permutations(range(n)))
    assert cnt==sum(a.values())
    assert sum(Fraction(c,b) for (b,_),c in a.items())==1
    w=max(max(s) for _,s in a)
    # Every antichain can be the maximal set of an ideal.
    w0=max(sum((mask>>i)&1 for i in range(n)) for mask in range(1<<n)
           if all(not(mask>>i&1) or not(p[i]&mask) for i in range(n)))
    assert w==w0
    for t in range(1,w+1):
        for j in range(1,n+1):
            kept=sum(c for (_,s),c in a.items() if sum(q<=t for q in s)>=j)
            assert kept<=t**j*w**(n-j)
    return cnt,n*w

s=0
for n in range(1,7):
    rows=[checks(p) for p in orders(n)]
    print('n',n,'natural orders',len(rows),'extensions',sum(x for x,_ in rows),
          'threshold tests',sum(y for _,y in rows))
    s+=len(rows)
assert s==5231
print('PASS 5231 natural orders, path weights, width, forward and reverse counts')

