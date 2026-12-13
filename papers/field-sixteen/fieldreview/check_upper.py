#!/usr/bin/env python3
"""Build explicit 6, 8, 9 product witnesses for the three nested domains."""
import independent7 as t
from itertools import product,combinations

if not __debug__:
    raise RuntimeError("Use assertions")

# F4 as {0,1,w,1+w}. F16 as F4 + z F4.
K=(0,1,6,7)
z=2
w=6
assert t.mul(w,w)==w^1
coords={a^t.mul(z,b):(a,b) for a,b in product(K,repeat=2)}
assert len(coords)==16
assert all(coords[x][1] in (0,1) for x in range(8))

def one_pair(x,y,restricted):
    count=0
    def gate(a,b):
        nonlocal count
        assert a in (0,1) and b in (0,1)
        count+=1
        return a&b
    def inner(u,v,bit=False):
        r,s=K.index(u),K.index(v)
        u0,u1=r&1,r>>1
        v0,v1=s&1,s>>1
        if bit:
            assert u1==0
            return gate(u0,v0) ^ t.mul(w,gate(u0,v1))
        c0=gate(u0,v0)
        c1=gate(u1,v1)
        c2=gate(u0^u1,v0^v1)
        return c0^c1^t.mul(w,c2^c0)
    a,b=coords[x]
    c,d=coords[y]
    f=inner(a,c)
    g=inner(b,d,restricted)
    h=inner(a^b,c^d)
    result=f^t.mul(z,h^f^g)^t.mul(t.mul(z,z),g)
    assert t.mul(x,y)==result
    assert count==9-int(restricted)

for x,y in product(range(16),repeat=2):
    one_pair(x,y,False)
    if x<8:
        one_pair(x,y,True)
print("PASS 256 full products with nine AND, 128 restricted products with eight AND")

lines=[t.tt(6,lambda i:t.dot(i,m)) for m in range(64)]
# Greedy extraction of a raw-factor basis of one accepted six-bit space.
for index,V in enumerate(sorted(t.cats)):
    gates=[]
    D=list(lines[1<<j] for j in range(6))
    for a,b in combinations(range(1,64),2):
        g=lines[a]&lines[b]
        if not t.rest(g,V) and t.rest(g,t.basis(D)):
            gates.append((a,b))
            D.append(g)
    assert len(D)==12 and len(gates)==6
    vals=t.span(D)
    coeff=[vals.index(q) for q in t.q_outputs(6)]
    for x,y in product(range(8),repeat=2):
        i=x+8*y
        state=i+sum((t.dot(i,a)&t.dot(i,b))<<(6+j) for j,(a,b) in enumerate(gates))
        assert sum(t.dot(state,c)<<j for j,c in enumerate(coeff))==t.mul(x,y)
    if index==0:
        print("Six-bit example, packed row masks in decimal")
        print("Input index x + 8y. Each pair of masks specifies one AND of two parities.")
        print("AND masks",gates)
        print("Output bits 0 through 3, parities of input bits followed by six ANDs",coeff)
print("PASS all 19 accepted local spans yield six raw-factor gates on all 64 inputs")

