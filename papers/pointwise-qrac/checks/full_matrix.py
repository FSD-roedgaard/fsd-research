"""Build every density and effect in the full 16-dimensional space."""
import numpy as np
from itertools import product
if not __debug__: raise RuntimeError("Use assertions.")
I=np.eye(2)
X=np.array([[0,1],[1,0]])
Y=1j*np.array([[0,-1],[1,0]])
Z=np.diag([1,-1])
k=np.kron
G=np.array([k(X,I),k(Y,I),k(Z,X),k(Z,Y),k(Z,Z)])
P=np.array([k(X,I),k(Y,I),k(Z,I),k(I,X),k(I,Y)])
words=np.array(list(product([-1,1],repeat=5)))
def flag(j,s):
    row=np.ones(5,dtype=int)
    row[(j+1)%5]=-1
    row[j]=s
    return tuple(row)
special={flag(j,s):(j,s) for j in range(5) for s in [-1,1]}
assert len(special)==10
def dot(x,ops):return sum(t*op for t,op in zip(x,ops))
def T(z):return (2*I+dot(z,[X,Y,Z]))/4
def blank():return np.zeros((16,16),dtype=complex)
def eq(a,b):np.testing.assert_allclose(a,b,atol=1e-12,rtol=0,equal_nan=False)
def psd(a):
    eq(a,a.conj().T)
    assert np.linalg.eigvalsh(a).min()>-1e-12
def density(x):
    M=blank()
    if tuple(x) in special:
        j,s=special[tuple(x)]
        M[j,j]=0.5
        M[5:9,5:9]=(np.eye(4)+s*G[j])/8
    else:M[9:13,9:13]=k(T(x[:3]),T(x[3:]))
    psd(M)
    eq(M.trace(),1)
    return M
def single(i):
    M=blank()
    for j in range(5):M[j,j]=flag(j,0)[i]
    M[5:9,5:9]=G[i]
    M[9:13,9:13]=P[i]
    for s in [-1,1]:psd(np.eye(16)+s*M)
    return M
def guess(y):
    M=blank()
    if tuple(y) in special:
        j,s=special[tuple(y)]
        M[j,j]=0.5
    M[5:9,5:9]=(np.eye(4)+dot(y,G)/np.sqrt(5))/32
    M[9:13,9:13]=k(I+dot(y[:3],[X,Y,Z])/np.sqrt(3),I+dot(y[3:],[X,Y])/np.sqrt(2))/32
    M[13:,13:]=np.eye(3)/32
    psd(M)
    return M
R=np.array(list(map(density,words)))
O=np.array(list(map(single,range(5))))
Q=np.array(list(map(guess,words)))
eq(Q.sum(axis=0),np.eye(16))
eq(np.einsum('xij,kji->xk',R,O)*words,0.5)
bias=(np.einsum('xij,yji->xy',R,Q)@words)*words
eq(bias.imag,0)
eq(bias.real.min(),1/(2*np.sqrt(5)))
for y in words:
    C=sum(s*y[j]*density(flag(j,s)) for j,s in special.values())/10
    M=blank()
    M[5:9,5:9]=dot(y,G)/40
    eq(C,M)
    eq(np.linalg.eigvalsh(C).max(),np.sqrt(5)/40)
def squared(y,u):
    W=np.eye(16)+dot(y*u,O)
    return (np.einsum("ij,jk->ik",W,W)+np.eye(16)-sum(t*t*np.einsum("ij,jk->ik",M,M) for t,M in zip(u,O)))/64
for u in [np.ones(5)/np.sqrt(5),np.arange(5)/6]:
    F=np.array([squared(y,u) for y in words])
    for M in F:psd(M)
    eq(F.sum(axis=0),np.eye(16))
    eq(np.einsum('yk,yij->kij',words,F),u[:,None,None]*O)
print("PASS 32 densities, 160 separate and joint scores, 32 dual matrices, two universal POVMs")
print("Worst error %.12f, excess above 3/8 %.12f"%((1-bias.real.min())/2,(1-bias.real.min())/2-3/8))
