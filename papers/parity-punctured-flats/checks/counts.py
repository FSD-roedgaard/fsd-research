"""Independent audit of the short count and series tails, using exact arithmetic."""
from collections import Counter
from fractions import Fraction as F
from math import factorial
if not __debug__:raise RuntimeError("Use assertions.")
H=Counter()
for i in range(512):
    rows=[(i>>(3*j))&7 for j in range(3)]
    H[tuple(v for v in range(1,8) if any((v&row).bit_count()%2 for row in rows))]+=1
assert Counter((len(s),n) for s,n in H.items())==Counter({(0,1):1,(4,7):7,(6,42):7,(7,168):1})
# Select odd column counts by XOR. There are 8 even and 7 odd choices per column.
count=Counter()
for mask in range(128):
    x=0
    for i in range(7):
        if mask>>i&1:x^=i+1
    if not x:count[mask.bit_count()]+=1
assert count==Counter({0:1,3:7,4:7,7:1})
assert sum(n*8**(7-j)*7**j for j,n in count.items())==21360375
assert 2*F(1,3)**73/(73*(1-F(1,9)))<F(1,10**32)
assert F(3,factorial(36))<F(1,10**32)
assert 218*7-3==1523
print("PASS 512 masks, 21360375 ordered counts, log/exp remainders, dimension 1523")
print("Previous minus new threshold",F('0.42729823688903')-F('0.42729736'))
