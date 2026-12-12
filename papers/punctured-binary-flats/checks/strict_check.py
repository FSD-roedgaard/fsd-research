"""Exhaustive dictionary and mark checks on the four-dimensional binary space."""
from collections import Counter
from itertools import combinations, product
from math import prod
from fractions import Fraction

def power_entropy(seq):
    c = Counter(seq)
    n=sum(c.values())
    return Fraction(n**n,prod(v**v for v in c.values()))

def planes():
    # Every 3-space in dimension 4 is the kernel of a unique nonzero form.
    for mask in range(1,16):
        W=[a for a in range(1,16) if bin(a & mask).count("1")%2==0]
        a,b=W[:2]
        c=next(v for v in W if v not in (a,b,a^b))
        L=[a,b,a^b,c,c^a,c^b,c^a^b]
        assert sorted(L)==W
        yield L

def main():
    V=range(16)
    rows=[[tuple(x^l for l in L) for L in planes()] for x in V]
    ws=[[(sum(1<<y for y in Y),Y) for Y in r] for r in rows]
    cases=0
    tot=0
    best=17
    maxoutside=Counter()
    for mask in range(65536):
        A=[j for j in V if mask>>j&1]
        M=len(A)
        Y={}
        for x in V:
            if x not in A:
                idx=next((z for u,z in ws[x] if u&mask==u),None)
                if idx is not None:Y[x]=idx
        k=len(Y)
        if M+k==16 and all(any(u&mask==u for u,_ in ws[x]) for x in A):
            best=min(M,best)
        if k==0:continue
        maxoutside[M]=max(maxoutside[M],k)
        cases+=1
        tot+=k
        mult=Counter(tuple(x^t for t in row) for x,row in Y.items())
        # B is 2^(k b) for the mean information left after the space is revealed.
        B=prod(t**t for t in mult.values())
        assert (441*k**5)**k*B**2 <= (M**7*(M*(M-1)*(M-2)+84*k)**2)**k
        by_x={x:set(z) for x,z in Y.items()}
        if cases%127==1 or M==7:
            counts=Counter(a^b for a,b in product(A,repeat=2))
            left=3*sum(counts[x^y] for x,R in by_x.items() for y in R)
            right=0
            full=0
            for a,b,c in combinations(A,3):
                x=a^b^c
                if x not in Y:continue
                j=sum(v in by_x[x] for v in (a,b,c))
                assert j in (0,1,3)
                right+=6*j
                full+=6*(j==3)
            assert full==42*k and left==right
            assert left<=M*(M-1)*(M-2)+84*k
            # Exact strict entropy and average deficit in multiplicative form.
            if k>=2:
                P=prod(power_entropy([Y[x][j] for x in Y]) for j in range(7))
                Q=prod(power_entropy([(Y[x][i],Y[x][j]) for x in Y])
                       for i,j in combinations(range(7),2))
                U=prod(power_entropy([x^Y[x][j] for x in Y]) for j in range(7))
                assert P**13>k**(35*k)
                assert k**(21*k)*U**2*B**14 <= P**5*Q
                assert P**50 >= (k**k * B)**133
                assert P**13 >= k**(35*k) * B**14
    print("Dictionaries checked",65536)
    print("Dictionaries with outside witnesses",cases,"anchors",tot)
    print("Maximum outside coverage",sorted(maxoutside.items()))
    print("Minimum complete cardinality in dimension four",best)
    print("PASS")
if __name__=='__main__':main()
