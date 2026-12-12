"""Exact split validity checks, CPython 3.9+, standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import prod
from itertools import combinations
from random import Random
if not __debug__:
    raise SystemExit("Enable Python assertions.")
rng=Random(310317)

def rank(entries):
    # Sparse Gaussian elimination over Q
    rows=defaultdict(dict)
    for (s,t),z in entries.items():
        if z: rows[s][t]=F(z)
    pivots={}
    for row in rows.values():
        while row:
            t=min(row)
            q=row[t]
            if t not in pivots:
                pivots[t]={j:w/q for j,w in row.items()}
                break
            for j,w in pivots[t].items():
                new=row.get(j,0)-q*w
                if new: row[j]=new
                else: row.pop(j,None)
    return len(pivots)

def e(c):
    # 2^(N H) from integer atom multiplicities
    n=sum(c.values())
    return F(n**n,prod(x**x for x in c.values()))

def raw_trial(d,n,s,uniform,full=False):
    m=2**d-1; idx=range(1,m+1)
    xs=rng.sample(range(2**n),s)
    weights={x:(1 if uniform else rng.randrange(1,4)) for x in xs}
    totals={x:w*w for x,w in weights.items()}
    N=sum(totals.values())
    def entropy(labels):
        c=Counter()
        for x in xs: c[labels[x]]+=totals[x]
        return e(c)
    U={0:{x:0 for x in xs}}
    for v in idx:
        if v&(v-1):
            U[v]={x:U[v&(v-1)][x]^U[v&-v][x] for x in xs}
        else:
            U[v]={x:rng.randrange(2**n) for x in xs}
    Y={i:{x:x^U[i][x] for x in xs} for i in idx}
    A={i:set(Y[i].values()) for i in idx}
    D={i:set(U[i].values()) for i in idx}
    M={i:{(Y[i][x],U[i][x]):weights[x] for x in xs} for i in idx}
    S={i:dict.fromkeys(M[i],1) for i in idx}
    r0={i:rank(S[i]) for i in idx}
    r1={i:rank(M[i]) for i in idx}
    h=e(totals); a=prod(entropy(Y[i]) for i in idx)
    b=c=F(0)
    for k in range(3,d+1):
        prev=F(2**(k-1)-1,2**(k-2)-1)
        b,c=1+2*(2*b+c)/prev,1+2*c/prev
    B=2**(d-1)-1
    assert b*B==int(b*B) and c*B==int(c*B)
    # Compare in factored form. A bit-length bound avoids materializing huge rank powers.
    ratio=h**B/a
    rr,ss=prod(r0.values()),prod(r1.values())
    eb,ec=N*int(b*B),N*int(c*B)
    if m*(ratio.numerator.bit_length()-ratio.denominator.bit_length()+1)>eb*(rr.bit_length()-1)+ec*(ss.bit_length()-1):
        assert ratio**m <= rr**eb*ss**ec
    pairs=[(i,j) for i in idx for j in idx if i!=j]
    if not full and len(pairs)>64:pairs=rng.sample(pairs,64)
    checked=0; conditional=0
    for i,j in pairs:
        k=i^j
        # On support of first matrix, the row and a given c specify b.
        for z in A[k]:
            W={(a,t^z):w*S[j].get((t^z,a^z),0) for (a,t),w in M[i].items()}
            W={p:w for p,w in W.items() if w}
            assert W=={(Y[i][x],Y[j][x]):weights[x] for x in xs if Y[k][x]==z}
            assert rank(W)<=r1[i]*r0[j]
            masses={p:w*w for p,w in W.items()}
            rows=Counter(); cols=Counter()
            for (a0,t),w in masses.items(): rows[a0]+=w;cols[t]+=w
            assert e(rows)*e(cols)<=e(masses)*rank(W)**sum(masses.values())
            checked+=1
        for z in D[j]:
            H={(a,t):w*S[k].get((a^z,t^z),0) for (a,t),w in M[i].items()}
            H={p:w for p,w in H.items() if w}
            assert H=={(Y[i][x],U[i][x]):weights[x] for x in xs if U[j][x]==z}
            assert rank(H)<=min(r1[i]*r0[k],r0[i]*r1[k])
            assert rank(dict.fromkeys(H,1))<=r0[i]*r0[k]
            conditional+=1

    return (checked,conditional)
if __name__=='__main__':
    for d in range(2,7):
        results=[raw_trial(d,n,s,u) for n,s in [(2,3),(3,8),(4,12)] for u in [False,True]]
        print('d',d,'laws',len(results),'pair / quotient checks',tuple(map(sum,zip(*results))))
    print('PASS')

