"""Numerical audit of identities in fair.tex, including off-stationary data.
Runs under NumPy only. The code does not import the counterexample searches.
See fair_verify.tex for the residual formulas. Floating-point checks, no proof.
"""
import os
for var in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS'):
    os.environ[var]='1'
import numpy as np
from itertools import product
from collections import defaultdict,Counter

# Contract explicitly. Some BLAS paths raised warnings even on signed permutation products.
def mm(a,b):return np.einsum('...ik,...kj->...ij',a,b,optimize=False)
def adj(a):return a.conj().swapaxes(-1,-2)
def herm(a):return (a+adj(a))*.5
def hs(a,b):return (a.conj()*b).real.sum(axis=(-2,-1))
def sq(a):return hs(a,a)
def tr(a):return np.trace(a,axis1=-2,axis2=-1).real
def fun(a,f):
    v,u=np.linalg.eigh(herm(a))
    return mm(u*f(v)[...,None,:],adj(u))
def words(r):return np.array(list(product([1,-1],repeat=r)))
def root(a):return fun(a,np.sqrt)
def cube(k):
    # Full cube signed permutation representation, then compress to even parity.
    n=2**k;X=words(k);H=np.zeros((n,n))
    for j in range(k):
        H[np.arange(n)^(2**(k-1-j)),np.arange(n)]=X[:,:j].prod(axis=1)/np.sqrt(k)
    assert np.max(abs(mm(H,H)-np.eye(n)))<1.e-12
    odd=X.prod(axis=1)<0
    V=(H*odd+np.eye(n)*(~odd))[~odd,:]
    O=mm(V[None,:,:]*X.T[:,None,:],V.T)/(2*np.sqrt(1-1/k))
    return O
def unitary(n,rng):
    return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]

peaks=defaultdict(float);counts=Counter()
def check(label,a,b):
    err=np.max(abs(a-b))/(1+max(np.max(abs(a)),np.max(abs(b))))
    peaks[label]=max(peaks[label],float(err))
    assert err<5.e-9, (label,err,a,b)
def positive(label,a):
    err=max(0.,float(-np.min(a)))
    peaks[label]=max(peaks[label],err)
    assert np.min(a)>-5.e-9,(label,np.min(a))

def audit(O,Y,kappa,mode):
    station=mode!='off stationary'
    counts[mode]+=1
    r,n=O.shape[:2];I=np.eye(n);X=words(r);q=r-1;g=np.sqrt(q/r)
    c=1+g;t=1/g-1;gamma=g/c;lam=r*g-2*gamma;mu=2*gamma*kappa
    check('constants',np.array([r*c*(2-c),q*(1-2*gamma)/gamma**2]),1.)
    check('reflections',mm(O,O),I)
    Lx=g*np.einsum('xi,ijk->xjk',X,O)-lam*I
    H=root(Y);Hi=np.linalg.inv(H)
    A0=mm(mm(H,Lx),H)
    Q=fun(A0,lambda a:a>1.e-11)
    Z=mm(H,Q);R=mm(Z,H);T=mm(Q,A0)/mu;W=T.sum(axis=0)
    A=mm(mm(Q,Y),Q)
    S=R.sum(axis=0);B=np.einsum('xi,xjk->ijk',X,R)
    M=herm(mm(O,B));P=herm(mm(mm(H,W),Hi))
    positive('cap',np.linalg.eigvalsh(Y-R))
    positive('positive part',np.linalg.eigvalsh(T))
    positive('compressed cap',np.linalg.eigvalsh(A-kappa*T))
    check('linear optimum',tr(mm(Lx,R)).sum(),np.maximum(np.linalg.eigvalsh(A0),0).sum())
    check('resolution',g*M.sum(axis=0),lam*S+mu*P)
    check('right resolution',(mm(R,Lx)).sum(axis=0),mm(mm(mu*H,W),Hi))
    if station:
        check('stationary W',W,Y)
        check('stationary sign',mm(O,B),fun(B,abs))
        check('stationary value',g*abs(np.linalg.eigvalsh(B)).sum()-lam*tr(S),mu)
    m=sq(S);b=hs(S,Y);d=sq(Y)
    bw=hs(S,P);dw=hs(W,Y);ww=sq(W)
    check('cross trace',bw,tr(mm(mm(Q.sum(axis=0),Y),W)))
    L=b-sq(A).sum()
    check('cap deficit',L,hs(R,Y-R).sum())
    positive('trace inequalities',np.array([L,b-L-kappa*dw,dw]))
    if station:positive('stationary b>=d',b-d)
    # Work with every unordered coordinate test and every ordered pair of words.
    h=(r-mm(X,X.T))//2;off=h>0;mid=(h>0)&(h<r);ant=h==r
    G=mm(adj(Z[:,None]),Z[None,:]);G2=sq(G)
    V=kappa*(mm(T[:,None],Q[None,:])+mm(Q[:,None],T[None,:]))
    J=kappa*(mm(T[:,None],Q[None,:])-mm(Q[:,None],T[None,:]))
    z=G2[off].sum();hG=(h*G2).sum()
    check('pair overlaps',G2,hs(R[:,None],R[None,:]))
    check('z',z,m-b+L)
    check('distance identity',sq(B).sum(),r*m-2*hG)
    Zv=m-3*b+2*d
    f1=sq(mm(O,B)-M).sum();f2=sq(M-M.mean(axis=0)).sum()
    shift=sq(lam*S+mu*P)-sq(lam*S+2*gamma*Y)
    check('first estimate',2*gamma**2*Zv+2*q*(L+hG-z)+q*(f1+f2)+shift,0.)
    if station:
        check('stationary shift',shift,4*gamma*(kappa-1)*(lam*b+gamma*(kappa+1)*d))
    E=0.;penalty=0.;usum=np.zeros_like(G);same=np.zeros_like(G)
    for i in range(r):
        U=mm(mm(adj(Z[:,None]),(I-X[:,i,None,None]*O[i])[:,None]/2),Z[None,:])
        mask=X[:,i,None]==X[None,:,i]
        usum+=U;same[mask]+=U[mask]
        check('opposite signs',(U+adj(U.swapaxes(0,1)))[~mask],G[~mask])
        check('matching signs',(U-adj(U.swapaxes(0,1)))[mask],0.)
        energy=sq(U[mask]).sum();E+=energy
        Si=(S+mm(mm(O[i],S),O[i]))/2
        check('pinching',energy,sq((Si-M[i])/2))
        penalty+=.25*(sq(S-Si)+sq(mm(O[i],B[i])-M[i]))
    check('upper energy',E+penalty,(m-kappa*bw)/c-hG/2)
    check('full row equation',c*usum,G-kappa*(mm(T[:,None],Q[None,:])))
    C=(2-c*h)[:,:,None,None]*G-V
    check('pair equation',2*c*same,C)
    check('antipodes',C[ant],0.)
    cost=np.zeros_like(G2)
    cost[mid]=r*sq(C[mid])/(r-h[mid])
    diag=sq(A-kappa*T).sum()
    lowergap=r*c*c*E-diag-.25*cost.sum()
    positive('lower energy',lowergap)
    check('V and J',sq(V)-sq(J),4*kappa**2*hs(T[:,None],T[None,:]))
    check('diagonal expansion',diag,b-L-2*kappa*dw+kappa**2*ww-.25*(sq(V)-sq(J))[off].sum())
    check('total tilt',hs(V-G,G)[off].sum(),2*kappa*(bw-dw)-z)
    F=-sq(V)+cost+2*r*c*c*(h-1)*G2
    rem=np.zeros_like(F)
    rem[off]=r*c*c*(h[off]-1)*(1+1/(h[off]*g*g))*G2[off]
    factor=(r*(2-c*h[mid])+(r-h[mid])*t)/h[mid]
    rem[mid]+=h[mid]/(r-h[mid])*sq(V[mid]-factor[:,None,None]*G[mid])
    check('completed square',F[off]-2*t*hs(V-G,G)[off],rem[off])
    positive('remainder',rem)
    e1=b-2*kappa*dw+kappa**2*ww+(r*c*c/2-1)*L+r*c*(kappa*bw-b)-(m-b)/2
    check('combined estimate',e1+.25*(sq(J)+F)[off].sum()+lowergap+r*c*c*penalty,0.)
    base=-Zv/(2*g)+(kappa-1)*(r*c*b+t*(b-d))+(kappa-1)**2*d+(r*c*c/2-1-t/2)*L
    resid=-(2+t)*kappa*(dw-d)+kappa**2*(ww-d)+(r*c+t)*kappa*(bw-b)
    gaps=.25*(sq(J)+rem)[off].sum()+lowergap+r*c*c*penalty
    check('final residual identity',base+resid+gaps,0.)
    if station:check('stationary conclusion',base+gaps,0.)
    if mode=='equality':check('contact gaps',np.array([gaps,Zv,L,f1,f2]),0.)

def main():
    rng=np.random.default_rng(8080108)
    for r in range(2,7):
        for k in sorted({2,r,max(2,r-1)}):
            D=2**(k-1)
            O=np.concatenate([cube(k),np.repeat(np.eye(D)[None],r-k,axis=0)])
            U=unitary(D,rng)
            val=2-(1+np.sqrt(1-1/r))*k*(1-np.sqrt(1-1/k))
            audit(mm(mm(U,O),adj(U)),np.eye(D)/D,val,'equality' if k==r else 'shorter cube')
        # Direct sum with a perfectly readable sector, with complex mixing of the basis.
        D=2**(r-1)
        O=np.zeros((r,D+1,D+1));O[:,:D,:D]=cube(r);O[:,D,D]=1
        U=unitary(D+1,rng);Y=mm(mm(U,np.diag([.59/D]*D+[.41])),adj(U))
        audit(mm(mm(U,O),adj(U)),Y,1.,'equality')
        for n in (2,3,6):
            for kappa in (.37,1.,1.13,2.3):
                U=unitary(n,rng)
                vals=np.exp(rng.uniform(-4.,1.,n))
                Y=mm(mm(U,np.diag(vals/vals.sum())),adj(U))
                O=[]
                for _ in range(r):
                    U=unitary(n,rng);v=rng.integers(1,n)
                    O.append(np.eye(n)-mm(2*U[:,:v],adj(U[:,:v])))
                audit(np.array(O),Y,kappa,'off stationary')
    print('NumPy',np.__version__,'counts',dict(counts))
    for key in sorted(peaks):print(key,format(peaks[key],'.6g'))
    print('Largest residual',max(peaks.values()))
    print('PASS. No actual violating stationary instance is assumed or generated.')
if __name__=='__main__':main()

