"""Exact arithmetic and evaluation controls. CPython 3.10+, standard library."""
from itertools import combinations
from math import comb
import random, json

def bittrans(v, mode):
    v=v[:]
    d=1
    while d<len(v):
        for start in range(0,len(v),2*d):
            for i in range(start,start+d):
                a,b=v[i],v[i+d]
                if mode=='walsh':v[i],v[i+d]=a+b,a-b
                elif mode=='integer':v[i+d]=b-a
                elif mode=='anf':v[i+d]=a^b
                else:raise ValueError(mode)
        d*=2
    return v

def v2(nonzero):
    assert nonzero
    return (nonzero&-nonzero).bit_length()-1

def family(q,degrees,maxs):
    monomials=[sum(1<<j for j in row) for d in degrees for row in combinations(range(q),d)][:maxs]
    s=len(monomials)
    n=q+s
    def evaluate(x,y):
        h=sum(((x>>(q+i))&1)*int((x&m)==m) for i,m in enumerate(monomials))
        return ((x&y).bit_count()+h)&1
    z=[evaluate(x,y) for y in range(1<<n) for x in range(1<<n)]
    # Explicit prefix gates and final absorbed products
    for i in range(1<<(2*n)):
        x=i&((1<<n)-1)
        y=i>>n
        gates={1<<j:(x>>j)&1 for j in range(q)}
        for j,m in enumerate(monomials):
            a=1<<(m.bit_length()-1)
            gates[m]=gates[a]&gates[a^m]
            y^=gates[m]<<(q+j)
        assert (x&y).bit_count()&1==z[i]
    a=bittrans(z,'anf')
    degree=max(i.bit_count() for i,b in enumerate(a) if b)
    assert degree==1+max(m.bit_count() for m in monomials)
    b=bittrans([1-2*i for i in z],'walsh')
    assert set(abs(v) for v in b)=={1<<n}
    return dict(q=q,N=n,s=s,degree=degree,expected_gates=n+s,rows=len(z),walsh_magnitude=1<<n)

def coefficient_controls():
    rng=random.Random(7192026)
    count=0
    for n in range(1,11):
        for t in range(8):
            for _ in range(8):
                wires=[[1]*(1<<n)]+[[(x>>i)&1 for x in range(1<<n)] for i in range(n)]
                def affine():
                    mask=rng.getrandbits(len(wires))
                    return [sum(a for j,a in enumerate(vals) if mask>>j&1)&1 for vals in zip(*wires)]
                def gate():
                    return [a&b for a,b in zip(affine(),affine())]
                for j in range(t):wires.append(gate())
                out=affine()
                for j in range(n+1):out=[a^b for a,b in zip(out,gate())]
                for m,c in enumerate(bittrans(out,'integer')):
                    if c:assert m.bit_count() <= t+2+2*v2(c)
                count+=1
    return count
def symmetric_controls():
    count=0
    for n in range(1,257):
        for i in range(1,n.bit_length()):
            d=1<<i
            s=n//d
            a=d*s
            z=sum((-1)**(a-j)*comb(a,j)*int(j&d!=0) for j in range(a+1))
            assert v2(z)==s-1
            count+=1
    return count

def marker_controls():
    # All slices of degree s on s inputs. Check the preservation law at
    # each nonzero affine pivot direction after restricting its operand.
    count=0
    for s in range(1,5):
        for h in range(1<<(1<<s)):
            if not h.bit_count()&1:continue
            for pivot in range(1,1<<s):
                # Parity of each half counts the top coefficient there.
                ii=sum(1<<x for x in range(1<<s) if (x&pivot).bit_count()&1)
                assert ((h&ii).bit_count()+(h&~ii).bit_count())%2==1
                count+=1
    return count

def coded_case():
    # F4 multiplication coordinates. x=a0+a1*w and y=b0+b1*w, w^2=w+1.
    def H(x):
        a,b,c,d,u,w=[(x>>j)&1 for j in range(6)]
        r=a*c
        s=b*d
        t=(a^b)*(c^d)
        P,Q=r^s,t^r
        assert P==a*c^b*d and Q==a*d^b*c^b*d
        return u*P^w*Q
    def graph(x,z):return H(x)^((x&z).bit_count()&1)
    z=[1-2*graph(x,y) for x in range(64) for y in range(64)]
    assert set(map(abs,bittrans(z,'walsh')))=={64}
    checks=0
    for m in (1,2,3):
        p=[H(x+(m<<4)) for x in range(16)]
        for l in range(1,16):
            for b in (0,1):
                domain=[x for x in range(16) if (l&x).bit_count()&1==b]
                # Test against restrictions of every affine function
                assert all(any(p[x]!=((x&k).bit_count()^c)&1 for x in domain)
                           for k in range(16) for c in (0,1))
                checks+=1
    return checks
if __name__=="__main__":
    if not __debug__:raise RuntimeError("enable assertions")
    print(json.dumps({
      'staircase':[family(q,range(2,d+1),s) for q,d,s in
                   [(2,2,1),(3,2,1),(3,2,2),(3,2,3),(3,3,4),(4,2,4)]],
      'random_integer_quadratic_readouts':coefficient_controls(),
      'symmetric_power_of_two_cases':symmetric_controls(),
      'full_degree_anchor_pivots':marker_controls(),
      'F4_hyperplane_component_tests':coded_case()
    },indent=2,sort_keys=True))
