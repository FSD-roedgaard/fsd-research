"""Second, standalone verification of the fair optimum in Q(sqrt(6)).
Uses four integer specializations of a cubic, finite tree vectors, and a
dyadic lower rational Gram bracket independent of the construction."""
from pathlib import Path
from itertools import permutations,product
from math import factorial,isqrt
import json,sys

def psd(rows,den,rad):
    n=len(rows); prec=1<<96; high=1<<2048; h=isqrt(rad*high*high)
    assert h*h<rad*high*high<(h+1)**2
    m=[[0]*n for _ in range(n)]
    for i,row in enumerate(rows):
        assert len(row)==n-i
        for u,(a,b) in enumerate(row):
            j=i+u
            low=((a*high+b*h+min(b,0))*prec)//(den*high)
            ceil=-(-((a*high+b*h+max(b,0))*prec)//(den*high))
            assert ceil-low<=2
            m[i][j]=m[j][i]=low
    # Every entry differs by at most two units from the lower rounded
    # integer; in the symmetric matrix this costs <=2n in operator norm.
    for i in range(n):m[i][i]-=2*n
    prev=1
    for k in range(n):
        pivot=m[k][k]
        assert pivot>0,('nonpositive minor',k)
        for i in range(k+1,n):
            for j in range(i,n):
                z,r=divmod(pivot*m[i][j]-m[k][i]*m[k][j],prev)
                assert not r
                m[i][j]=m[j][i]=z
        prev=pivot
    return n

def check(path):
    d=json.loads(Path(path).read_bytes())
    assert (d['r'],d['degree'])==(3,5)
    rad=d['radical'];mode=d.get('section','endpoint')
    assert (mode,rad) in [('endpoint',6),('high',6),('low',3)]
    if mode=='endpoint':assert d['t']==[3,1,2]
    else:assert d['alpha']==[0,-1,6] and d['beta']==[2,1,4]
    den=d['den'];assert den>0
    lengths=[psd(d[key],den,rad) for key in ('S','Q')]
    words=[tuple()]; level=words
    for step in range(10):
        level=[w+(i,) for w in level for i in range(3) if not w or w[-1]!=i];words=words+level
    index={w:i for i,w in enumerate(words)};assert len(index)==3070
    short=[w for w in words if len(w)<=5];count=len(short)
    # Precompute action of inverse path on columns, by running along the rooted tree.
    table=[]
    for a in short:
        table.append([])
        for b in short:
            u=list(a[::-1])
            for k in b:
                if u and u[-1]==k:u.pop()
                else:u.append(k)
            table[-1].append(index[tuple(u)])
    perms=[[index[tuple(p[j] for j in w)] for w in words] for p in permutations(range(3))]
    def calculate(z,key,basis):
        rows=d[key]
        coeff=[[0]*count for _ in range(count)]
        vec=[[(i,a+z*b) for i,a,b in v] for v in d[basis]]
        for i,r in enumerate(rows):
            for j,v in enumerate(vec):
                a,b=rows[min(i,j)][abs(i-j)]
                g=a+z*b
                for h,x in vec[i]:
                    assert 0<=h<count
                    for k,y in v:coeff[h][k]+=x*y*g
        c=[0]*len(words)
        for i,r in enumerate(coeff):
            for j,amount in enumerate(r):c[table[i][j]]+=amount
        out=[0]*len(words)
        for p in perms:
            for i,j in enumerate(p):out[j]+=c[i]
        return out
    def reduce(pol,j):
        a,u,v,y=[p[j] for p in pol]
        b2=(u+v-2*a)//2; b13=(u-v)//2
        b3=(y-a-4*b2-2*b13)//6; b1=b13-b3
        assert [a+b1*z+b2*z*z+b3*z**3 for z in (0,1,-1,2)]==[a,u,v,y]
        return a+rad*b2,b1+rad*b3
    f=[calculate(z,'S','B') for z in (0,1,-1,2)]
    q=[calculate(z,'Q','C') for z in (0,1,-1,2)]
    scale=6*den
    for i,w in enumerate(words):
        a,b=reduce(f,i);c,h=reduce(q,i)
        target=(-3,-3) if not w else (3,1) if len(w)==1 else (0,0)
        k=6
        if mode!='endpoint':target=(0,-2) if not w else (2,1) if len(w)==1 else (0,0);k=12
        # 6*(1-t), 6*t/3 with t=(3+sqrt6)/2.
        assert k*(a-c)==scale*target[0] and k*(b-h)==scale*target[1],(i,w)
        mult=sum(__import__('math').prod(sign[j] for j in w) for sign in product((-1,1),repeat=3))
        assert mult*a==scale*(not w) and mult*b==0
    print('PASS',mode,rad,'real embedding, two independent lower dyadic Gram brackets,',*lengths,'strict integer pivots')
    print('PASS 3070 free coefficients by four independent integer specializations and explicit 8-sign reconstruction')
    print('PASS operational supporting line', mode, 'for unrestricted fair queries.')
if __name__=='__main__':
    for f in sys.argv[1:]:check(f)
