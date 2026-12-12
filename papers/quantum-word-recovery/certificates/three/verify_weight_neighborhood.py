"""Compute exact finite-field ranks for perturbing the three-bit optimal certificate.
With --integer all modular elimination uses int64. Otherwise two matrix products per
panel may use binary64, with an exact-integer bound of 64*(1009-1)^2 in each sum.
"""
import os,sys,itertools,json
from collections import defaultdict
from pathlib import Path
import numpy as np
INTEGER='--integer' in sys.argv
DT=np.int64 if INTEGER else np.float64
def parity(w):
 x=0
 for i in w:x^=1<<i
 return x
def mult(u,v):
 out=list(reversed(u))
 for i in v:
  if out and out[-1]==i:out.pop()
  else:out.append(i)
 return tuple(out)
np.seterr(all="ignore")
pp=1009
root=next(i for i in range(pp) if i*i%pp==6)
def pivot(mat):
 m=mat.copy().astype(np.int64)%pp;n=len(m);z=np.arange(n)
 m=np.hstack([m,np.eye(n,dtype=np.int64)])
 for k in range(n):
  ix=np.flatnonzero(m[k:,k])
  assert len(ix)
  i=k+ix[0]
  if k!=i:m[[i,k]]=m[[k,i]]
  m[k,k:]=(m[k,k:]*pow(int(m[k,k]),-1,pp))%pp
  b=m[:,k].copy();b[k]=0;m[:,k:]=(m[:,k:]-b[:,None]*m[k,k:])%pp
 return m[:,n:]
def rankmod(A):
 A=np.asarray(A,dtype=DT);answer=0
 assert np.max(abs(A))<pp+1
 while A.shape[1] and A.shape[0]:
  m,n=A.shape;b=min(n,64)
  T=A[:,:b].astype(np.int64);piv=[];z=np.arange(m);r=0
  for j in range(b):
   ix=np.flatnonzero(T[r:,j])
   if not len(ix):continue
   i=r+ix[0]
   if i!=r:T[[r,i]]=T[[i,r]];z[[r,i]]=z[[i,r]]
   if r+1<m:
    c=T[r+1:,j]*pow(int(T[r,j]),-1,pp)%pp
    T[r+1:,j:] = (T[r+1:,j:] - c[:,None]*T[r,j:])%pp
   piv.append(j);r+=1
   if r==m:break
  if not r:A=A[:,b:];continue
  block=A[np.ix_(z[:r],piv)].astype(np.int64)
  if m==r:answer+=r;break
  ii=pivot(block)
  # Both floating point products are exact integer arithmetic here: their inner dimensions ≤64 and entries ≤1008.
  H=(A[np.ix_(z[r:],piv)]@ii.astype(DT))%pp
  A=(A[z[r:],b:]-H@A[z[:r],b:])%pp
  answer+=r
 return answer
def canonical(w):return min(w,w[::-1])
def chain(k,mm):
 h=np.eye(4,dtype=np.int64)
 for j in k:h=h@mm[j]%pp
 return h
def go():
 pz=json.loads(Path(__file__).with_name('three_bit_optimal.json').open().read())
 W=[q for i in range(6) for q in itertools.product(range(3),repeat=i) if all(a!=b for a,b in zip(q,q[1:]))];n=len(W)
 def cols(key):
  r=np.zeros((n,len(pz[key])),dtype=np.int64)
  for i,row in enumerate(pz[key]):
   for j,a,b in row:r[j,i]=(a+root*b)%pp
  return r
 B=cols('B');C=cols('C');print('bases',rankmod(B),rankmod(C),flush=True)
 pairs=defaultdict(list)
 for i,f in enumerate(W):
  for j,q in enumerate(W):pairs[canonical(mult(f,q))].append((i,j))
 keys=sorted(pairs,key=lambda k:(len(k),k));coords=[]
 def ff(h):
  i,j=np.triu_indices(len(h));return (h[i,j]*np.where(i!=j,2,1))%pp
 rows=[]
 for k in keys:
  i,j=zip(*pairs[k]);sb=ff(B[list(i)].T@B[list(j)]);qc=ff(C[list(i)].T@C[list(j)])
  rows.append(np.r_[sb,-qc]);coords.append((0,k))
  if not parity(k):rows.append(np.r_[sb,0*qc]);coords.append((1,k))
 A=np.stack(rows)%pp
 print('full map',A.shape,'computing modular rank',flush=True)
 rr=rankmod(A);print('maprank',rr,'codim',len(coords)-rr,flush=True)
 # universal compatibility functionals on (L=F-H, N=sign average F)
 ws=list(itertools.product(range(2),repeat=3));ev=[v for v in ws if sum(v)%2==0];I=np.eye(4,dtype=np.int64);states=[]
 for w in ws:
  if sum(w)%2==0:states.append(np.outer(I[:,ev.index(w)],I[:,ev.index(w)]))
  else:
   v=np.zeros(4,dtype=np.int64)
   for j in range(3):
    q=list(w);q[j]^=1;v[ev.index(tuple(q))]=(-1)**sum(w[:j])
   states.append(np.outer(v,v)*pow(3,-1,pp)%pp)
 As=np.stack([sum((-1)**w[i]*P for w,P in zip(ws,states))*root*pow(4,-1,pp)%pp for i in range(3)])
 # Confirm full row rank for all physical face constraints, now and locally.
 V=np.stack([chain(q,As) for q in W])
 det=np.array([[(-1)**((i&parity(q)).bit_count()) for q in W] for i in range(8)])
 qb=np.vstack([det[1:],(V@(I-states[0])).reshape(n,-1).T])%pp
 qc=np.vstack([det[:1],(V@states[0]).reshape(n,-1).T])%pp
 assert rankmod(qb)==19 and rankmod(qc)==5
 assert np.all(qb@B%pp==0) and np.all(qc@C%pp==0)
 print('PASS face constraints ranks 19 and 5',flush=True)
 derivatives=[]
 for du in [(1,0,-1),(0,1,-1)]:
  ps=[]
  for w,P in zip(ws,states):
   dP=np.zeros((4,4),dtype=np.int64)
   if sum(w)%2:
    vect=[]
    for i in range(3):
     q=list(w);q[i]^=1;vect.append(ev.index(tuple(q)))
    for i in range(3):
     for j in range(3):
      k,l=vect[i],vect[j];dP[k,l]=(3*pow(2,-1,pp)*(du[i]+du[j])*P[k,l])%pp
   ps.append(dP)
  ao=np.stack([(root*pow(4,-1,pp)*sum((-1)**w[i]*P for w,P in zip(ws,ps))+3*du[i]*pow(4,-1,pp)*As[i])%pp for i in range(3)])
  derivatives.append((ps,ao))
 amb=[]
 for tag,k in coords:
  orbit=set([k,k[::-1]])
  mat=sum(chain(x,As) for x in orbit)*pow(len(orbit),-1,pp)%pp
  cond=[1 if not tag else -8]
  extra=(8*mat if tag else 0*I)
  for w,P in zip(ws,states):
   sign=(-1)**sum(w[i] for i in k)
   d=sign*mat if tag==0 else 0*I
   cond.extend(((I-P)@d@P%pp).ravel().tolist())
   extra-= (np.trace(P@d)%pp)*P
  cond.extend(extra.ravel().tolist())
  for ps,ad in derivatives:
   dmat=np.zeros((4,4),dtype=np.int64)
   for ww in orbit:
    for j,i in enumerate(ww):dmat=(dmat+chain(ww[:j],As)@ad[i]@chain(ww[j+1:],As))%pp
   dmat=dmat*pow(len(orbit),-1,pp)%pp
   value=8*np.trace(dmat) if tag else -sum((-1)**sum(w[i] for i in k)*np.trace(dp@mat+P@dmat) for w,P,dp in zip(ws,states,ps))
   cond.append(value%pp)
  amb.append(cond)
 constraints=np.array(amb,dtype='int64').T%pp
 print('compatibility rank',rankmod(constraints), 'annihilator check',np.max(abs(constraints@A)%pp),flush=True)
 assert np.all((constraints@A)%pp==0)
 assert rankmod(constraints)+rr==len(coords)
 print('PASS exact complementary rank minors over F_1009; symbol sqrt(6) maps to',root,flush=True)
if __name__=='__main__':go()
