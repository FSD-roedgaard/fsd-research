"""Second decimal audit. Integer counts, natural logarithms, atanh enclosures.
No import of the other interval or entropy scripts."""
from fractions import Fraction as F
from functools import lru_cache
if not __debug__: raise SystemExit('Use assertions')
@lru_cache(None)
def near(a,b):
    assert 0<b<=a<=2*b
    t=F(a-b,a+b)
    lo=2*sum(t**i/i for i in range(1,52,2))
    return lo,lo+2*t**53/(53*(1-t*t))
def logint(a):
    k=a.bit_length()-1
    return [x+k*y for x,y in zip(near(a,1<<k),near(2,1))]
def scaled_entropy(parts):
    # n times entropy in nats via n ln n - sum n_i ln n_i
    size=sum(parts)
    return [size*logint(size)[i]-sum(c*logint(c)[1-i] for c in parts if c) for i in (0,1)]
N=7*10**21
X=N*1054446//10**8
assert 10**8*X==1054446*N
# 1.38596*10^-8 = 138596 / 10^13, beta=679007 / 10^12
A=X*138596//10**13
B=(N-X)*679007//10**12
assert A*10**13==X*138596 and B*10**12==(N-X)*679007
assert (X-A)%7==0 and B%7==0
counts=[[N-X-B]+[B//7]*7,[A]+[(X-A)//7]*7]
assert sum(map(sum,counts))==N
outputs={sum(c for x,row in enumerate(counts) for i,c in enumerate(row) if (x+bin(i&v).count('1'))%2) for v in range(1,8)}
assert len(outputs)==1
Y=outputs.pop()
assert F(Y,N)==F(282464892620708807,62500000000000000000)
h=scaled_entropy([X,N-X])
a=scaled_entropy([Y,N-Y])
s=[(u+v)/3 for u,v in zip(*map(scaled_entropy,counts))]
D=[h[i]-s[1-i] for i in (0,1)]
E=[a[i]-s[1-i] for i in (0,1)]
assert min(D)>0 and min(E)>0
lo,hi=E[0]/D[1],E[1]/D[0]
assert F(42729823688902,10**14)<lo<=hi<F(42729823688903,10**14)
print("PASS common denominator",N,"ones",X,"image ones",Y)
print("Exact floors of lower and upper ratio enclosure times 10^17:",lo*10**17//1,hi*10**17//1)
print("PASS rational verification of the final strict bound")
