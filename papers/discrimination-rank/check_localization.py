"""Exact/rational controls for kernel trimming and the spectral-layer obstruction."""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as sp


def column_subspace(cols, rows):
    basis = cols.columnspace()
    return sp.Matrix.hstack(*basis) if basis else sp.zeros(rows, 0)


def trim(blocks):
    """Rank calculation only: the synthesis lemma allows arbitrary linear maps."""
    v = sp.Matrix.hstack(*blocks)
    null = v.nullspace()
    dep = sp.Matrix.hstack(*null) if null else sp.zeros(v.cols, 0)
    offset = 0
    new = []
    for a in blocks:
        local = dep[offset:offset+a.cols, :]
        basis = column_subspace(local, a.cols)
        assert basis.cols <= len(null)
        new.append(a*basis)
        offset += a.cols
    reduced = sp.Matrix.hstack(*new)
    assert reduced.cols - reduced.rank() == len(null)
    assert reduced.cols <= len(blocks)*len(null)
    assert reduced.rank() <= (len(blocks)-1)*len(null)
    return len(null), reduced.cols, reduced.rank()


def main():
    rng = Random(2738901)
    cases = 0
    for n,d in product(range(2,8),range(2,8)):
        for repeat in range(3):
            ranks = [rng.randint(0,min(3,d)) for _ in range(n)]
            blocks = [sp.Matrix(d,k,lambda i,j:rng.randrange(-2,3)) for k in ranks]
            trim(blocks)
            cases += 1
    print('PASS',cases,'integer synthesis operators; their restricted kernels and dimensions')
    for n in range(2,12):
        for l in range(1,4):
            basis = sp.eye(n) - sp.ones(n)/n
            blocks = [sp.kronecker_product(basis[:,i],sp.eye(l)) for i in range(n)]
            assert trim(blocks) == (l,n*l,(n-1)*l)
            q = [F(n,n-1)*(a*a.T) for a in blocks]
            assert all(p*p==p for p in q)
            assert sum(q,sp.zeros(n*l,n*l)) == F(n,n-1)*sp.kronecker_product(basis,sp.eye(l))
    print('PASS 30 regular simplex tensor families; exact orthogonal projections and sharp trim')
    # Tracial bound for classical rational catalogues and arbitrary spectral mixtures.
    for _ in range(60):
        n = rng.randint(2,10)
        counts = [[rng.randint(0,14) for x in range(n)] for k in range(6)]
        loss = sum(sum(c)-max(c) for c in counts)
        a = []
        for i in range((n-1).bit_length()):
            a.append(sum(min(sum(c[j] for j in range(n) if ((j>>i)&1)==b) for b in (0,1)) for c in counts))
        assert loss*loss-2*loss*sum(a)+F(2,n)*sum(v*v for v in a)<=0
    print('PASS 60 exact commuting records, all-prior multi-bit dephased losses')
    # Tracial-simplex/edge examples and anti-concentration of sharp cuts.
    for h in range(2,70):
        s=F(1,h)
        t=s*s
        lam=1-s**3
        c=lam*(2*t/(1+t*t)) # sharp spectral-cut commutator
        # B/C=t/(1+sqrt(1-t²)) from the two eigenvalues; hence B<=t C.
        e=lam*t*t/(1+t*t)+s**3/2
        assert c/e>F(h,2)
        assert t*c/e<=F(4,h)
        m=sp.diag(1+t,1-t)
        o=sp.Matrix([[0,1],[1,0]])
        ident=sp.eye(2)
        for p in [(ident+o)/2,(ident-o)/2]:
            q=m*p*m
            assert (m-q).det()==0 and (m-q).trace()>0
            assert (m-q)*p==sp.zeros(2)
        assert m*o*m==(1-t*t)*o
    print('PASS 68 rational spectral ladders with exact primal/dual contact; B/e -> 0 and C/e -> infinity')


if __name__ == '__main__':
    main()
