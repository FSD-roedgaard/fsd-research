"""Checks of the storage and communication proofs. All probability arithmetic is integral."""
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as Rat
import random,json
if not __debug__:raise RuntimeError("assertions required")
def dot(x,y):return (x&y).bit_count()%2
def rank(cols):
    b={}
    for v in cols:
        while v:
            j=v.bit_length()
            if j not in b:b[j]=v;break
            v^=b[j]
    return len(b)
def pair():
    out={}
    for p in [2,3,5,7]:
        pairtests=0
        for u,x,y,a,b in product(range(p),repeat=5):
            assert ((x+b-u)*(y+a)-(x-u)*y-(b-u)*a-a*x-b*y)%p==0
            pairtests+=1
        vals=[(i,j,i*j%p) for i,j in product(range(p),repeat=2)]
        forms=list(product(range(p),repeat=3))[1:]
        sizes=[max(Counter(sum(x*y for x,y in zip(a,v))%p for v in vals).values()) for a in forms]
        assert max(sizes)==2*p-1
        collisions=[]
        for a in forms:
            ix=next(i for i,v in enumerate(a) if v)
            if a[ix]!=1:continue
            fibres=Counter(tuple((x-y*v[ix])%p for x,y in zip(v,a)) for v in vals)
            collisions.append(max(fibres.values()))
        assert max(collisions)==p and len(set(vals))==p*p
        out[p]=[pairtests,len(forms),len(collisions),max(sizes),max(collisions),1]
    return out
def messages():
    # Explicit arbitrary encoders and full uncharged local functions, binary case.
    rng=random.Random(708324)
    tests=records=0
    for m,n in [(2,3),(3,2),(3,3)]:
        masks=list(range(1,2**m))
        fam=[(i,) for i in masks]+[(i,j) for i,j in combinations(masks,2)]
        if m==3:fam+=[x for x in combinations(masks,3) if rank(x)==3]
        for b in [0,1,2,3,4]:
            size=2**(m*n)
            for _ in range(3):
                msg=[rng.randrange(2**b) for _ in range(size)]
                table=[[rng.randrange(2**m) for _ in range(2**n)] for _ in range(2**b)]
                total=[0]*len(fam);allok=rowok=0
                for A in range(size):
                    errs=[table[msg[A]][y]^sum(dot(A>>(i*n),y)<<i for i in range(m)) for y in range(2**n)]
                    allok+=errs.count(0);rowok+=sum(m-e.bit_count() for e in errs)
                    records+=len(errs)
                    sums=[sum(1-2*dot(c,e) for e in errs)**2 for c in range(2**m)]
                    for j,cs in enumerate(fam):
                        v=1
                        for c in cs:v*=sums[c]
                        total[j]+=v
                for j,cs in enumerate(fam):
                    assert total[j]<=size*2**(b+n*len(cs))
                    tests+=1
                for t in range(1,m+1):
                    assert max(0,Rat(allok,size*2**n)-Rat(2)**(t-1-m))**(2*t)<=Rat(2)**(b-n*t)
                    assert max(0,2*Rat(rowok,m*size*2**n)-1-Rat(t-1,m))**(2*t)<=Rat(2)**(b-n*t)
    return dict(encoder_decoder_pairs=45,tested_words=records,independent_mask_tests=tests)
def scalar():
    cases=0
    for n in range(1,8):
        for k in range(n+1):
            omitted=2**n-2**k
            hits=sum(dot(a&omitted,y)==0 for a in range(2**n) for y in range(2**n))
            assert hits*2==4**n+2**(k+n)
            cases+=1
    return cases
def price(m,n):
    assert n%2==0 and m>=2
    h=n//2
    return dict(rows=m,cols=n, units="binary AND, binary XOR, extra stored bits",
      direct=[m*n,m*(n-1),0],standard_setup=[m*h,m*(h-1),m],
      standard_online=[(m+1)*h,m*n+h-1+m*(h+1),m],
      shifted_setup=[(m-1)*h,(m-1)*(2*h-1),m-1],
      shifted_online=[(m+1)*h,2*m*h+h-1+m*h+m-1,m-1])
print(json.dumps(dict(pair_tests_forms_lines_max1_max2_max3=pair(),messages=messages(),
    exact_single_row_cases=scalar(),accounting=price(64,128)),indent=2,sort_keys=True))
