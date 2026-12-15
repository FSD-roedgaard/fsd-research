"""Extension of fair_verify.py to weighted separating questions and fractional kernels.
Original helper routines are imported from fair_verify in this directory.
"""
from fair_verify import *
def audit(O,Y,kappa,mode,X,w,fractional=False):
    station=mode=='equality'
    counts[mode]+=1
    ell,n=O.shape[:2];I=np.eye(n);r=w.sum();q=r-1;g=np.sqrt(q/r)
    c=1+g;t=1/g-1;gamma=g/c;lam=r*g-2*gamma;mu=2*gamma*kappa
    check('constants',np.array([r*c*(2-c),q*(1-2*gamma)/gamma**2]),1.)
    check('reflections',mm(O,O),I)
    Lx=g*np.einsum('xi,ijk->xjk',X*w,O)-lam*I
    H=root(Y);Hi=np.linalg.inv(H)
    A0=mm(mm(H,Lx),H)
    Q=fun(A0,lambda a:a>1.e-11)
    if lam<0:counts['subset: negative lambda']+=1
    if fractional:
        # Hermitian strict contraction on the entire kernel, generally nondiagonal.
        for x,hx in enumerate(A0):
            eig,vec=np.linalg.eigh(hx);ker=vec[:,abs(eig)<1.e-11]
            u=ker.shape[1]
            if not u:continue
            counts['kernel dimensions']+=u
            U=mm(ker,unitary(u,np.random.default_rng(900+x)))
            Q[x]+=mm(U*np.linspace(.24,.81,u),adj(U))
        assert np.max(abs(mm(Q,Q)-Q))>.08
    Q2=mm(Q,Q)
    Z=mm(H,Q);R=mm(Z,adj(Z));T=mm(Q,A0)/mu;W=T.sum(axis=0)
    A=mm(mm(Q,Y),Q)
    S=R.sum(axis=0);B=np.einsum('xi,xjk->ijk',X,R)
    M=herm(mm(O,B));P=herm(mm(mm(H,W),Hi))
    positive('cap',np.linalg.eigvalsh(Y-R))
    positive('positive part',np.linalg.eigvalsh(T))
    positive('compressed cap',np.linalg.eigvalsh(A-kappa*T))
    check('linear optimum',tr(mm(Lx,R)).sum(),np.maximum(np.linalg.eigvalsh(A0),0).sum())
    check('resolution',g*(M*w[:,None,None]).sum(axis=0),lam*S+mu*P)
    check('right resolution',(mm(R,Lx)).sum(axis=0),mm(mm(mu*H,W),Hi))
    if station:
        check('stationary W',W,Y)
        check('stationary sign',mm(O,B),fun(B,abs))
        check('stationary value',g*(w*abs(np.linalg.eigvalsh(B)).sum(axis=1)).sum()-lam*tr(S),mu)
    m=sq(S);b=hs(S,Y);d=sq(Y)
    bw=hs(S,P);dw=hs(W,Y);ww=sq(W)
    check('cross trace',bw,tr(mm(mm(Q2.sum(axis=0),Y),W)))
    L=b-sq(A).sum()
    check('cap deficit',L,hs(R,Y-R).sum())
    positive('trace inequalities',np.array([L,b-L-kappa*dw,dw]))
    if station:positive('stationary b>=d',b-d)
    # Work with every unordered coordinate test and every ordered pair of words.
    h=((X[:,None,:]!=X[None,:,:])*w).sum(axis=2)
    off=h>0;ant=abs(h-r)<1.e-12;mid=off&(~ant)
    assert np.min(h[off])>=1-1.e-12 and np.count_nonzero(off)==len(X)*(len(X)-1)
    G=mm(adj(Z[:,None]),Z[None,:]);G2=sq(G)
    V=kappa*(mm(T[:,None],Q[None,:])+mm(Q[:,None],T[None,:]))
    J=kappa*(mm(T[:,None],Q[None,:])-mm(Q[:,None],T[None,:]))
    z=G2[off].sum();hG=(h*G2).sum()
    check('pair overlaps',G2,hs(R[:,None],R[None,:]))
    check('z',z,m-b+L)
    check('distance identity',(w*sq(B)).sum(),r*m-2*hG)
    Zv=m-3*b+2*d
    f1=(w*sq(mm(O,B)-M)).sum();f2=(w*sq(M-(M*w[:,None,None]).sum(axis=0)/r)).sum()
    shift=sq(lam*S+mu*P)-sq(lam*S+2*gamma*Y)
    check('first estimate',2*gamma**2*Zv+2*q*(L+hG-z)+q*(f1+f2)+shift,0.)
    if station:
        check('stationary shift',shift,4*gamma*(kappa-1)*(lam*b+gamma*(kappa+1)*d))
    E=0.;penalty=0.;usum=np.zeros_like(G);same=np.zeros_like(G)
    for i in range(ell):
        U=mm(mm(adj(Z[:,None]),(I-X[:,i,None,None]*O[i])[:,None]/2),Z[None,:])
        mask=X[:,i,None]==X[None,:,i]
        usum+=w[i]*U;same[mask]+=w[i]*U[mask]
        if np.any(~mask):check('opposite signs',(U+adj(U.swapaxes(0,1)))[~mask],G[~mask])
        check('matching signs',(U-adj(U.swapaxes(0,1)))[mask],0.)
        energy=sq(U[mask]).sum();E+=w[i]*energy
        Si=(S+mm(mm(O[i],S),O[i]))/2
        check('pinching',energy,sq((Si-M[i])/2))
        penalty+=w[i]*.25*(sq(S-Si)+sq(mm(O[i],B[i])-M[i]))
    check('upper energy',E+penalty,(m-kappa*bw)/c-hG/2)
    check('full row equation',c*usum,G-kappa*(mm(T[:,None],Q[None,:])))
    C=(2-c*h)[:,:,None,None]*G-V
    check('pair equation',2*c*same,C)
    if ant.any():check('antipodes',C[ant],0.)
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
    K=kappa-1
    first=Zv+q/gamma**2*L+2*K*(lam/gamma*b+(2+K)*d)
    firstres=(sq(lam*S+mu*P)-sq(lam*S+mu*Y))/(2*gamma**2)
    firstgaps=q/gamma**2*(hG-z+.5*(f1+f2))
    joint=2*g*c/(1-g)*(L+K*b)+2*c*(K+K*K)*d
    check('arbitrary-r cancellation',first+2*g*base,joint)
    check('arbitrary-r identity',joint+firstres+firstgaps+2*g*(resid+gaps),0.)
    if station:check('stationary conclusion' ,base+gaps,0.)
    if mode=='equality':check('contact gaps',np.array([gaps,Zv,L,f1,f2]),0.)

def main():
    rng=np.random.default_rng(7238492)
    for ell in range(2,7):
        # Negative lambda from a weighted family on two complementary labels.
        for r in (1.0005,1.125,1.27,1.41,1.9):
            X=np.stack([np.ones(ell),-np.ones(ell)])
            w=r*rng.dirichlet(np.ones(ell))
            n=4
            U=unitary(n,rng)
            Y=mm(mm(U,np.diag([.25,.36,.28,.11])),adj(U))
            O=np.tile(mm(mm(U,np.diag([-1,1,1,-1])),adj(U)),(ell,1,1))
            audit(O,Y,1.,'equality',X,w)
            O=[]
            for _ in w:
                A=unitary(n,rng)
                O.append(mm(mm(A,np.diag([1,-1,-1,1])),adj(A)))
            audit(np.array(O),Y,1.18,'two labels',X,w)
        # Nontrivial weighted code, including tied and zero weights.
        for j in range(10):
            n=3+(j%3);number=min(2**ell,3+j)
            X=words(ell)[rng.permutation(2**ell)[:number]]
            w=rng.uniform(.2,1.,ell)
            h=((X[:,None,:]!=X[None,:,:])*w).sum(axis=2)
            w/=h[h>0].min()
            w=np.append(w,0.)
            X=np.column_stack([X,np.ones(number)])
            U=unitary(n,rng);v=rng.dirichlet(np.full(n,1.7))
            Y=mm(mm(U,np.diag(v)),adj(U))
            O=[]
            for _ in w:
                A=unitary(n,rng)
                O.append(np.eye(n)-mm(2*A[:,:1],adj(A[:,:1])))
            audit(np.array(O),Y,.6+.12*j,'weighted code',X,w)
    # The first two coordinates control one complementary pair of labels.
    # One positive and two zero modes can coexist in a pencil.
    for r in (1.125,1.27,1.8,2.,3.67):
        w0=1/(1+np.sqrt(1-1/r))
        w=np.array([w0,r-w0])
        X=np.array([[1,1],[-1,-1]])
        for j in range(3):
            n=6;U=unitary(n,rng);v=rng.dirichlet(np.full(n,1.5))
            Y=mm(mm(U,np.diag(v)),adj(U))
            O=np.array([np.diag([1,-1,-1,-1,1,1]),np.diag([1,1,1,-1,-1,-1])],complex)
            audit(O,Y,.84+.29*j,'fractional',X,w,True)
    print('NumPy',np.__version__,'counts',dict(counts))
    for key in sorted(peaks):print(key,format(peaks[key],'.6g'))
    print('Largest residual',max(peaks.values()))
    print('PASS. Synthetic off-stationary trials need not optimize the tests.')
if __name__=='__main__':main()
