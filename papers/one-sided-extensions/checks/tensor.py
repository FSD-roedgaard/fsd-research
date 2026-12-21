"""Direct tensor calculation. Standard Python 3.9+; exact fractions only.
Construct the Choi operator in tensor coordinates. No archived routines or
rational LP solutions are loaded. Exercise all partitions for k<d, k<=3,
2<=d<=5, plus the d=k=4 rectangle. Verify separable optima by a projector
witness and a matching product branch in these cases. No claim for all d,k.
"""
from fractions import Fraction as F
from itertools import permutations, product
from collections import defaultdict
from math import factorial, prod
if not __debug__: raise RuntimeError('Enable assertions')
def trim(a):
    return {i:v for i,v in a.items() if v}
def add(*terms):
    r=defaultdict(int)
    for a,v in terms:
        for i,x in v.items():
            r[i]+=a*x
    return trim(r)
def apply(A,v):
    return add(*[(x,A[i]) for i,x in v.items()])
def pr(A,v,r,values):
    # Test the proposed spectral subspace; impose eigen relation separately.
    for z in values:
        if z!=r:
            v=add((1,apply(A,v)),(-z,v))
            v=add((F(1)/(r-z),v))
    assert apply(A,v)==add((r,v))
    return v
def phase(shape,p):
    k=sum(shape)
    if len(shape)==1:
        return F(1,factorial(k))
    if shape[0]==1:
        inv=sum(i>j for h,i in enumerate(p) for j in p[h+1:])
        return F((-1)**inv,factorial(k))
    if shape==(2,1):
        # One copy selected by symmetry in first two positions, less Sym^3.
        return F(p[2]==2,2)-F(1,6)
    assert shape==(2,2)
    # Central projector on both copies via the character of S4.
    if all(p[p[i]]==i for i in range(4)):
        return F(1,6) if sum(i==j for i,j in enumerate(p))!=2 else 0
    return -F(1,12) if sum(i==j for i,j in enumerate(p))==1 else 0
def check(d,shape):
    k=sum(shape); N=range(d)
    assert len(shape)<d
    sols=[(p,phase(shape,p)) for p in permutations(range(k))]
    Q={}
    for v in product(N,repeat=k):
        t=defaultdict(int)
        for p,c in sols:
            t[tuple(v[i] for i in p)]+=c
        Q[v]=trim(t)
    D=sum(x.get(i,0) for i,x in Q.items())
    for i in Q:
        assert apply(Q,Q[i])==Q[i] and all(Q[j][i]==x for j,x in Q[i].items())
    # H = sum over k sites of |Omega><Omega| (unnormalized), tensored with
    # identity elsewhere.  Reference sector projector Q commutes with H.
    H={}
    for x in product(N,repeat=k+1):
        a=defaultdict(int)
        for j in range(k):
            if x[j]==x[-1]:
                for z in N:
                    a[x[:j]+(z,)+x[j+1:-1]+(z,)]+=1
        H[x]=dict(a)
    # Proposed distinct eigenvalues including 0. Verify on every projected column.
    v=shape+(0,)*(d-len(shape));n=[x+d-1-j for j,x in enumerate(v)]
    roots=[n[i] for i in range(d-1) if v[i]>v[i+1]]+[0]
    ranks=defaultdict(int)
    parts={r:{} for r in roots}
    for x in H:
        u={i+(x[-1],):a for i,a in Q[x[:-1]].items()}
        pieces={r:pr(H,u,r,roots) for r in roots}
        assert add(*[(1,y) for y in pieces.values()])==u
        for r,y in pieces.items():
            ranks[r]+=y.get(x,0)
            if x[-1]==d-1:
                parts[r][x[:-1]]={i[:-1]:a for i,a in y.items() if i[-1]==d-1}
    assert sum(ranks.values())==d*D and all(r>0 and r.denominator==1 for r in ranks.values())
    w=tuple(F(r*ranks[r],k*D) for r in roots)
    assert sum(w)==1
    # Build candidate interlacing vertices independently checked against
    # the leaf compressions of the actual Choi spectral projections.
    pts=[]
    for b in product(*(range(y,x+1) for x,y in zip(v,v[1:]))):
        z=[h+d-1-j for j,h in enumerate(b)]
        p=tuple(F(prod(r-j for j in z),prod(r-i for i in n if i!=r)) for r in roots)
        assert min(p)>=0 and sum(p)==1
        pts.append(p)
    # In these cases mass on the support separates the proposed vertices.
    # Resolve that single observable and check all others on its eigenspaces.
    alpha={1-p[-1]:p for p in pts}
    assert len(alpha)==len(pts)
    A={i:add((1,Q[i]),(-1,parts[0][i])) for i in Q}
    mult=defaultdict(int)
    for i,u in Q.items():
        pieces={a:pr(A,u,a,alpha) for a in alpha}
        assert add(*[(1,y) for y in pieces.values()])==u
        for a,y in pieces.items():
            mult[a]+=y.get(i,0)
            for r,t in zip(roots,alpha[a]):
                assert apply(parts[r],y)==add((t,y))
    assert all(x>0 and x.denominator==1 for x in mult.values())
    # A direct dual/primal sandwich. The event 'in support' yields loss
    # >= 1-max(alpha), and an attaining product sector matches it.
    t=1-max(alpha)
    p=alpha[max(alpha)]
    assert t==sum(abs(x-y) for x,y in zip(w,p))/2
    print('d',d,'shape',shape,'reference rank',D,'weights',','.join(map(str,w)),
          'support values',','.join(map(str,sorted(alpha))),'distance',t)
    if d==4 and shape==(2,1):
        assert D==20 and w==(F(1,2),F(1,2),0) and t==F(8,15)
        assert mult=={0:8,F(1,5):3,F(1,3):6,F(7,15):3}
        assert ranks=={0:64,5:6,3:10}
        assert alpha[F(7,15)]==(F(3,10),F(1,6),F(8,15))
        assert alpha[F(1,5)]==(F(1,5),0,F(4,5))
        assert alpha[F(1,3)]==(0,F(1,3),F(2,3))
    return t
def main():
    targets={2:[F(1,2)],3:[F(2,3),F(1,2)],4:[F(3,4),F(2,3),F(8,15)],
             5:[F(4,5),F(3,4),F(2,3)]}
    shapes=[[(1,)],[(2,),(1,1)],[(3,),(2,1),(1,1,1)]]
    for d,ts in targets.items():
        for ss,t in zip(shapes,ts):
            assert max(check(d,z) for z in ss)==t
    assert check(4,(2,2))==F(1,2)
    assert F(1,2)<F(8,15)<F(4,7)
    print('PASS direct spectral decompositions, compressed product weights,',
          'support witnesses and matching upper costs.')
    print('PASS nine complete small levels, plus one rectangular sector at d=k=4.')
    print('Finite tensor checks. Twirling, reference reduction and the general theorem require proof.')
if __name__=='__main__':main()
