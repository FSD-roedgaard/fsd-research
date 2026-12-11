"""Exact obstruction to a one-cell one-AND decoder on a quadratic level."""
from itertools import combinations

M=5
N=2*M
ROWS=1<<N
ALL=(1<<ROWS)-1
V=[sum(1<<x for x in range(ROWS) if x & (1<<i)) for i in range(N)]
PAIRS=list(combinations(range(N),2))
PRODS=[V[i]&V[j] for i,j in PAIRS]
FEATPOS=[PAIRS.index((2*i,2*i+1)) for i in range(M)]

def span(gens):
    ans=[0]
    for v in gens:
        ans += [a^v for a in ans]
    return ans

FEATURE=span([PRODS[i] for i in FEATPOS])
POLAR=span([1<<i for i in FEATPOS])
LOW=span(V)
def basis_add(b,w):
    while w:
        p=w.bit_length()-1
        if p not in b:
            b[p]=w
            return False
        w ^= b[p]
    return True

def reduces(b,w):
    while w:
        p=w.bit_length()-1
        if p not in b:
            return False
        w ^= b[p]
    return True

def polar_low():
    # (u,v) map to coefficients of their squarefree quadratic.
    ans={0}
    maps=[span([0 if j==i else 1<<PAIRS.index(tuple(sorted((i,j)))) for j in range(N)]) for i in range(N)]
    for b in range(1,1<<N):
        v=span([u[b] for u in maps])
        ans.update(v)
    assert len(ans)==1+((1<<N)-1)*((1<<N)-2)//6
    return ans

def vanishing_quadratics(D):
    # Produces every polar part whose quadratic restricts to an affine on D.
    b={}
    for v in [ALL]+V:
        basis_add(b,(v&D)<<len(PAIRS))
    zero=[]
    for i,table in enumerate(PRODS):
        w=((table&D)<<len(PAIRS)) | (1<<i)
        while w.bit_length()>len(PAIRS):
            p=w.bit_length()-1
            if p not in b:
                b[p]=w
                break
            w ^= b[p]
        else:
            zero.append(w)
    return span(zero)

def hard_masks(D):
    hard=set(range(1<<M))
    for v in LOW[1:]:
        for h in (v,v^ALL):
            d=D&h
            if not d:
                # An empty leaf lets an evaluator change behavior only outside D.
                continue
            b={}
            for f in [ALL]+V:
                basis_add(b,f&d)
            hard={c for c in hard if not reduces(b,FEATURE[c]&d)}
    return sorted(hard)

def run():
    low=polar_low()
    for w in range(2,M+1):
        for s in range(M-w+1):
            for sign in range(2):
                R=FEATURE[(1<<w)-1]
                for j in range(w,w+s):
                    R ^= V[2*j]
                D=R if sign else R^ALL
                W=vanishing_quadratics(D)
                hard=hard_masks(D)
                if not hard:
                    print('no hard masks',w,s,sign)
                    continue
                allowed={t^v for v in W for t in low}
                origin=hard[0]
                candidates=low.copy()
                for c in hard[1:]:
                    delta=POLAR[c^origin]
                    candidates={t for t in candidates if (t^delta) in allowed}
                    if not candidates: break
                print(w,s,sign,D.bit_count(),len(W),len(hard),len(candidates),hard,flush=True)
if __name__=='__main__':run()
