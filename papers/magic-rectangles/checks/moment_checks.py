"""Exact checks of 1+AB moment constructions for n=2,...,5.

Requires Python >=3.10, NumPy. All matrix products use Python integers.
The imaginary perturbation arrays store coefficients of i, not complex floats.
The base Gram is nd times that in the proof. All perturbations are scaled
to be integral. Tests complement, but do not replace, the general proof.
"""
from itertools import combinations
import numpy as np


def zeros(*shape):
    return np.zeros(shape, dtype=object)


def sign(t):
    return 1-2*(t.bit_count() % 2)


def rank_exact(array):
    """Integer row reduction, divided by row gcd after each operation."""
    from math import gcd
    A = array.copy()
    k = 0
    for j in range(A.shape[1]):
        for l in range(k,A.shape[0]):
            if A[l,j]:
                A[[k,l],:] = A[[l,k],:]
                break
        else:
            continue
        for l in range(k+1,A.shape[0]):
            if A[l,j]:
                row = A[k,j]*A[l,j:]-A[l,j]*A[k,j:]
                A[l,j:] = row//max(1,gcd(*row))
        k += 1
    return k


def dimension(n, d, signs):
    """Compute the diagonal ranks from independent spanning differences."""
    def basis(r):
        rows = []
        for t in (-1,1):
            indices = [j for j in range(n) if r[j]==t]
            for j in indices[1:]:
                v = zeros(n)
                v[indices[0]],v[j] = 1,-1
                rows.append(v)
        return rows
    from math import comb
    sectors = [basis(signs(R)) for R in range(1,d)]
    D0 = 0
    for s in sectors:
        for r in sectors:
            A = np.array([a*b for a in s for b in r],dtype=object)
            D0 += len(s)*len(r)-rank_exact(A)
    assert D0 == (n-2)**2*(d-1)**2 - n*(d-2)**2 + comb(n,2)
    return D0


def solve(s, r, H):
    """Integral doubled solution to the independent transport problems."""
    n = len(r)
    h = H @ r
    if len(set(r)) == 1:
        Z = -2 * H
    elif len(set(s)) == 1:
        Z = -2 * s[:, None] * H * r
    else:
        Z = np.diag(4*r*h)
        for a in (1, -1):
            I = [i for i in range(n) if s[i] == a]
            for b in (1, -1):
                J = [j for j in range(n) if r[j] == b]
                demand = {i: b*h[i]-sum(Z[i,J]) for i in I}
                demand.update({n+j: b*h[j]-sum(Z[I,j]) for j in J})
                graph = {v: [] for v in demand}
                for i in I:
                    for j in J:
                        if i != j:
                            graph[i].append(n+j)
                            graph[n+j].append(i)
                while demand:
                    root = next(iter(demand))
                    parent = {root: None}
                    order = [root]
                    for v in order:
                        for w in graph[v]:
                            if w not in parent:
                                parent[w] = v
                                order.append(w)
                    for v in reversed(order[1:]):
                        w = parent[v]
                        i, j = sorted((v, w))
                        Z[i,j-n] = demand[v]
                        demand[w] -= demand.pop(v)
                    assert demand.pop(root) == 0
    assert not Z.sum(1).any() and not (s @ Z).any()
    assert (Z @ r == 2*h).all() and (Z.sum(0) == 2*r*h).all()
    assert (np.diag(Z) == 4*r*h).all()
    return Z


def check(n):
    N = 1 << n
    d = N // 2
    m = n*d
    even = [x for x in range(N) if sign(x) == 1]
    odd = [x for x in range(N) if sign(x) == -1]
    edges = [(x, i) for x in even for i in range(n)]
    E = {edge: k for k, edge in enumerate(edges)}
    def row(x, i):
        return E[x, i] if sign(x) == 1 else m+E[x^(1<<i), i]
    def sector(R):
        R = min(R, (N-1)^R)
        return slice(n*R, n*(R+1))
    def signs(R):
        return np.array([sign((1<<i)&R) for i in range(n)], dtype=object)
    U = zeros(m,m)
    F = zeros(m,N)
    D = zeros(m,n-1)
    C = zeros(n,2*m,N)
    for k, (x, i) in enumerate(edges):
        F[k,x] = F[k,x^(1<<i)] = 1
        for R in range(d):
            U[k,R*n+i] = sign(R&x)
        if i:
            D[k,i-1] = 1
        else:
            D[k,:] = -1
    for x in range(N):
        for i in range(n):
            C[i,row(x,i),x] = 1
    V = C.sum(0)
    W = (V[None,:,:]-C)*np.array([signs(x) for x in range(N)],dtype=object).T[:,None,:]
    p = V[:,even].sum(1)
    I = np.eye(m,dtype=object)
    assert (U.T @ U == d*I).all()
    kernels = np.block([[F,D],[-F,D]])
    def verify(G, imag=False, scale=0):
        # Every kernel relation, including direction contrasts.
        assert (G.T == (-G if imag else G)).all()
        assert not (G @ kernels).any()
        assert p @ G @ p == m*scale
        VV = V.T @ G @ V
        assert (VV == scale*(F.T @ F)).all()
        assert not (G @ (V[:,odd].sum(1)-p)).any()
        # Bob words W[i] represent beta times u_i, avoiding radicals.
        for i in range(n):
            A = V.T @ G @ W[i]
            assert (A == W[i].T @ G @ V).all()
            assert (n*(W[i].T @ G @ W[i]) == (n-1)*VV).all()
            assert not (G @ (W[i][:,even].sum(1)-W[i][:,odd].sum(1))).any()
            assert all(A[x,x] == (n-1)*scale*sign((1<<i)&x) for x in range(N))
        # Orthogonality of entire same-row outcome groups.
        for x in range(N):
            for y in range(x):
                if sign(x) == sign(y):
                    assert all(G[row(x,i),row(y,j)] == 0 for i in range(n) for j in range(n))
        # Base gap on complement is at least 2d. This denominator
        # guarantees that G / denominator has norm strictly less than d.
        denominator = 1+max(abs(G).sum(1))//d
        assert max(abs(G).sum(1)) < denominator*d
        return denominator
    K = zeros(m,m)
    for R in range(d):
        s = signs(R)
        for i in range(n):
            J = [j for j in range(n) if s[i] == s[j]]
            for j in J:
                K[n*R+i,n*R+j] = 2+(n-2*len(J))*(i==j)
    K = U @ K @ U.T
    base = np.block([[m*I,K],[K.T,m*I]])
    verify(base,scale=m)
    rank = rank_exact(base)
    assert rank == 2*m-2*d-n+2
    assert rank_exact(kernels) == 2*d+n-2
    # Compute K independently by vectorization of the reference.
    def eps(x,y):
        t = x^y
        return sign(x & (t-1)) if t.bit_count()==1 else 0
    for a,(x,i) in enumerate(edges):
        for b,(z,j) in enumerate(edges):
            y,t = x^(1<<i), z^(1<<j)
            assert K[a,b] == d*eps(x,y)*eps(z,t)*eps(x,t)*eps(z,y)
    D0 = dimension(n,d,signs) if n>=3 else 0
    count = 0
    if n >= 4:
        L = zeros(m,m)
        delta = zeros(n,n)
        delta[0,1]=delta[2,3]=1
        delta[2,1]=delta[0,3]=-1
        L[sector(5),sector(10)] = delta
        L = U @ L @ U.T
        assert all(L[E[x,0],E[y,1]] != 0 for x in even for y in even)
        for imag in (False,True):
            verify(np.block([[0*I,L],[-L.T if imag else L.T,0*I]]),imag=imag)
    denominators = []
    for T in range(1,N-1):
        J = [i for i in range(n) if (1<<i)&T]
        for j,k in combinations(J[1:],2):
            i = J[0]
            H = zeros(n,n)
            H[i,j]=H[j,k]=H[k,i]=1
            H[j,i]=H[k,j]=H[i,k]=-1
            G = zeros(2*m,2*m)
            for x in range(N):
                idx = [row(x,l) for l in range(n)]
                G[np.ix_(idx,idx)] = (2*d*sign(x&T))*H
            Z = zeros(m,m)
            for R in range(d):
                S = R^T
                Z[sector(S),sector(R)] = solve(signs(S), signs(R), H)
            G[:m,m:] = U @ Z @ U.T
            G[m:,:m] = -G[:m,m:].T
            denominators.append(verify(G,imag=True))
            count += 1
    print(f"n={n} rank={rank} real_dim={D0} complex_real_dim={2*D0+count} "
          f"base=PASS cross={2*int(n>=4)} transport={count} "
          f"largest_safe_denominator={max(denominators,default='-')} PASS")


if __name__ == '__main__':
    for n in range(2,6):
        check(n)
