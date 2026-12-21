"""Finite comparison from the labels manuscript. Python 3.10+, standard library.
Usage: python3 finite_test.py [singlet|product] < records.txt
One pair per line, 'label bit', no header. Flag index 0..99999999, integer bit
1 = singlet or computational-basis disagreement. Independent uniform flags,
exactly the qubit Werner family and clean outcomes are required. CSV-like
diagnostics without arguments are arithmetic and synthetic controls only.
"""
from fractions import Fraction as F
from itertools import islice
from math import ceil, factorial
from random import Random
import sys
D=100_000_000
MODES={'singlet': (600_000,1200,(-3,5)), 'product': (1_200_000,5200,(-7,5))}
def run(stream, mode):
    cap,b,values=MODES[mode]
    first={}
    done=total=n=0
    for n,(x,y) in enumerate(islice(stream,cap),1):
        if not (isinstance(x,int) and 0<=x<D and y in (0,1)):
            raise ValueError('Bad record')
        if x not in first:
            first[x]=values[y]
        elif first[x]:
            total+=first[x]*values[y]
            first[x]=0
            done+=1
            if done==b:
                return ('far' if 4*total>43*b else 'near'),n,done,total
    if n<cap: raise ValueError('Incomplete record stream')
    return 'near',n,done,total
def exact(mode):
    n,b,v=MODES[mode]
    products=[x*y for x in v for y in v]
    width=F(max(products)-min(products),9)
    theta=F(9*n,10*D)
    s=D*(1-theta)*theta**2/2
    t=2*b*F(7,36)**2/width**2
    lower=(s-b)**2/(2*s)
    upper=n*(F(1,9)-F(1,162)-F(1,10))
    assert t>4 and s>b and lower>=20 and upper>20
    def exp_lower(x): return sum(F(x**i,factorial(i)) for i in range(13))
    assert 1/exp_lower(4)+2/exp_lower(20)<F(1,20)
    assert ceil(11*F(D,12))==91666667
    for i in range(101):
        p=F(i,100)
        r=p if mode=='singlet' else (1+2*p)/3
        assert (v[0]*(1-r)+v[1]*r)/3==8*p/3-1
    print(mode,'width',width,'Hoeffding exponent',t,'mean floor',int(s),
          'occupancy exponent floor',int(lower),'overflow exponent floor',int(upper))
def synthetic(mode,case,seed):
    rng=Random(seed)
    while True:
        x=rng.randrange(D)
        # Exact compatible cap or a population of one half p=1, one half p=0.
        # Third population is the degree-one extremizer with mean 3/4.
        num={'cap':3,'boundary':4*int(x<D//2),'mean_match':4*int(x<3*D//4)}[case]
        y=rng.randrange(4)<num if mode=='singlet' else rng.randrange(6)<2+num
        yield x,int(y)
def records():
    for line in sys.stdin:
        x,y=line.split()
        yield int(x),int(y)
if __name__=='__main__':
    if len(sys.argv)>1:
        if len(sys.argv)!=2 or sys.argv[1] not in MODES: raise ValueError('Use singlet or product')
        print(run(records(),sys.argv[1]))
    else:
        if not __debug__:raise RuntimeError('Enable assertions')
        for j,m in enumerate(MODES):
            exact(m)
            for k,case in enumerate(['cap','boundary','mean_match']):
                seed=971*j+k+47
                print('illustration',m,case,seed,*run(synthetic(m,case,seed),m))
        print('Arithmetic checks passed. Six seeded runs cannot estimate worst-case risk.')

