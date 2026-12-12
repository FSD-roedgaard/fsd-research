"""Exact lower bounds for image and compatibility ranks at four fair coordinates."""
if not __debug__:raise RuntimeError("assertions required")
from pathlib import Path
import numpy as np, itertools as it, math,sys
from collections import defaultdict
from verify_four import words,label
W=words();wi={w:k for k,w in enumerate(W)}
P,z=(1033,383) if "--second-prime" in sys.argv else (1009,149)
assert all(P%i!=0 for i in range(2,math.isqrt(P)+1))
assert math.gcd(5460*544824,P)==1
print("prime",P,"sqrt(3)",z,flush=True)
assert z*z%P==3
perms=list(it.permutations(range(4)))
def rev(w):return min(w,w[::-1])
def orb(w):return min(label(w),label(w[::-1]))
def prod(x,y):
 k=0
 while k<min(len(x),len(y)) and x[k]==y[k]:k+=1
 return rev(x[k:][::-1]+y[k:])
def act(p,w):return rev(tuple(p[i] for i in w))
def even(w):return all(w.count(i)%2==0 for i in range(4))
def components():
 # Matrix coefficients of irreducible representations of S_4.
 def chi(a,b):return (a==0)-(a==1)-(b==0)+(b==1)
 def pair(i,j):return j-1 if i==0 else i-1 if j==0 else 5-i-j
 for p in perms:
  sign=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
  v=chi(p[0],p[1]);u=chi(pair(p[0],p[1]),pair(p[0],p[2]))
  yield [1,sign,v,sign*v,u]
def row_basis(A):
 E=A.copy()%P; v=0;ix=list(range(len(A)));seen=[]
 for c in range(E.shape[1]):
  js=np.flatnonzero(E[v:,c])
  if not len(js):continue
  i=v+int(js[0]);E[[v,i]]=E[[i,v]];ix[v],ix[i]=ix[i],ix[v]
  u=E[v]*pow(int(E[v,c]),-1,P)%P
  E[v+1:]=(E[v+1:]-E[v+1:,c:c+1]*u)%P
  v+=1
  if v==len(E):break
 return ix[:v]
def project():
 # For each orbit and each irrep, retain independent rows of the matrix-unit projection.
 ids={};grp=defaultdict(list)
 for l in range(9):
  for w in it.product(range(4),repeat=l):
   if w>w[::-1] or any(i==j for i,j in zip(w,w[1:])):continue
   for h in range(1+even(w)):
    ids[(w,h)]=len(ids);grp[(orb(w),h)].append(w)
 print('rows',len(ids),'orbits',len(grp),flush=True)
 coeff=np.array(list(components())).T
 L=[];ds=[1,1,3,3,2]
 for c,d in zip(coeff,ds):
  blocks=[];m=0;v=0
  for (_,h),T in grp.items():
   lookup={w:j for j,w in enumerate(T)}
   Z=np.zeros((len(T),len(T)),dtype=np.int64)
   for p,a in zip(perms,c):
    if a==0:continue
    ix=[lookup[act(p,w)] for w in T]
    Z[ix,np.arange(len(T))]+=a
   rows=row_basis(Z)
   if len(rows):
    block=Z[rows];blocks.append(([ids[w,h] for w in T],block))
    m+=len(rows)
    if h:v+=len(rows)
  R=np.zeros((m,len(ids)),dtype=np.int16);j=0
  for cols,M in blocks:
   R[j:j+len(M),cols]=M;j+=len(M)
  L.append(R)
  print('irrep',d,m,'even',v,flush=True)
 assert sum(len(a)*d for a,d in zip(L,ds))==len(ids)
 return ids,L
def getdata():
 dat=np.load(Path(__file__).with_name('four.npz'),allow_pickle=False)
 out=[]
 for h in [0,1]:
  p,A,B,t=[dat[a+str(h)] for a in ('p','A','B','t')]
  q=np.delete(np.arange(len(W)),p)
  X=np.zeros((len(W),len(q)),dtype=np.int64)
  X[p]=(-(A+B*z)*pow(int(t),-1,P))%P
  X[q,np.arange(len(q))]=1
  assert all(len(W[i])<=(4 if h==0 else 3) for i in p)
  out.append((X,q))
 return out

def augmented(ids,O,seeds):
 polys=[]; qs=[]
 for X,q in O:
  polys.append([[(W[k],int(col[k])) for k in np.flatnonzero(col)] for col in X.T])
  qs.append({W[k]:j for j,k in enumerate(q)})
 def addpoly(A,h,i,j,v):
  for x,b in polys[h][i]:
   for y,c in polys[h][j]:
    w=prod(x,y);a=v*b*c
    if h==0:
     if even(w):A[w,1]+=a
     A[w,0]+=a
    else:A[w,0]-=a
 def vect(h,i,j):
  A=defaultdict(int)
  addpoly(A,h,i,j,1)
  for t in [1,0]:
   for d in range(12,8,-1):
    for w,k in list(A):
     if k!=t or len(w)!=d or A[w,k]%P==0:continue
     a=1-t
     x=w[:d//2][::-1];y=w[d//2:]
     addpoly(A,a,qs[a][x],qs[a][y], (-1 if a==0 else 1)*(A[w,k]%P))
     assert A[w,k]%P==0
  return {(w,k):v%P for (w,k),v in A.items() if v%P}
 A=np.zeros((len(seeds)*24,len(ids)),dtype=np.int64)
 for s,(h,i,j) in enumerate(seeds):
  V=vect(h,i,j)
  for t,p in enumerate(perms):
   for (w,k),v in V.items():A[24*s+t,ids[(act(p,w),k)]]=v
 return A.T

def differential():
 # Rows: scalar character; seven off-block equations; total probability; all rotation derivatives.
 K=np.zeros((8,16),dtype=np.int64)
 for j,x in enumerate([i for i in range(16) if bin(i).count('1')%2==0]):
  K[j,x]=2
  for i in range(4):K[j,x^(1<<i)]=(-1)**bin(x% (1<<i)).count('1')
 signs=np.array([[1-2*((k>>i)&1) for k in range(16)] for i in range(4)])
 O=np.array([(K*s)@K.T*pow(4*z,-1,P)%P for s in signs])
 assert (O@O%P==np.eye(8,dtype=np.int64)).all()
 cols=[]
 def get(Q,w,k):
  # derivative of tr Q times word, by simultaneous all skew generators at one index
  T=np.eye(8,dtype=np.int64);U=[T]
  for i in w:
   T=T@O[i]%P;U.append(T)
  c=[-16 if k else 1]+([0]*7 if k else (((T+T.T)[1:,0]*pow(2,-1,P))%P).tolist())+[np.trace(Q@T)]
  g=np.zeros((4,8,8),dtype=np.int64)
  V=Q
  for t in reversed(range(len(w))):
   i=w[t];A=V@U[t]%P
   g[i]+=(O[i]@A-A@O[i])
   V=O[i]@V%P
  # tr((O A - A O) E_kl-E_lk) is the (l,k) entry minus the (k,l) entry
  r,s=np.triu_indices(8,1)
  return np.r_[c,(g[:,s,r]-g[:,r,s]).ravel()]%P
 for w in W[:161]:
  C=np.ones(16,dtype=np.int64)
  for i in w:C*=signs[i]
  Q=-(K*C)@K.T*pow(4,-1,P)%P
  cols.append(get(Q,w,0))
  if even(w):
   cols.append(get(16*np.eye(8,dtype=np.int64),w,1))
 M=np.array(cols,dtype=np.int64).T
 ix=row_basis(M)
 print('contact rank',len(ix),ix,flush=True)
 assert len(ix)>=14
 return M
def independent_cols(M):
 # Prove rank over the selected finite field by pivoting. Entries in the live
 # submatrix below the pivot are reduced at each step.
 B=np.asarray(M,dtype=np.int64).copy()%P
 for i in range(B.shape[1]):
  js=np.flatnonzero(B[i:,i]);assert len(js)
  j=i+int(js[0]);B[[i,j]]=B[[j,i]]
  pivot=B[i,i:]*pow(int(B[i,i]),-1,P)%P
  H=B[i+1:,i:]
  H-=H[:,:1]*pivot
  H%=P
 return B.shape[1]
def picked(ids,R,O,extra,sel):
 # A column is a product of two short factors in one block or
 # a permutation of a linear combination with the high terms removed.
 pairs=[]
 for h,(X,q) in enumerate(O):
  n=int(np.sum(q<161)); a,b=np.triu_indices(n)
  pairs.extend((h,i,j) for i,j in zip(a,b))
 M=np.zeros((len(ids),len(sel)),dtype=np.int16)
 for k,c in enumerate(sel):
  if c>=len(pairs):M[:,k]=extra[:,c-len(pairs)];continue
  h,i,j=pairs[c];X=O[h][0];A=defaultdict(int)
  for x in np.flatnonzero(X[:,i]):
   for y in np.flatnonzero(X[:,j]):
    w=prod(W[x],W[y]);v=int(X[x,i])*int(X[y,j])
    if h==0:
     A[ids[w,0]]+=v
     if even(w):A[ids[w,1]]+=v
    else:A[ids[w,0]]-=v
  for r,v in A.items():M[r,k]=v%P
 Y=np.zeros((len(R),len(sel)),dtype=np.int64)
 for k,r in enumerate(R):
  cols=np.flatnonzero(r)
  assert len(cols)<=24 and np.max(abs(r[cols]))<=48
  Y[k]=(r[cols].astype(np.int64)@M[cols])%P
 return Y
def run():
 differential()
 ids,projectors=project()
 data=getdata()
 assert all(np.max(X)<P and np.min(X)>=0 for X,q in data)
 piv=np.load(Path(__file__).with_name('fixed.npz'),allow_pickle=False)
 seeds=piv['seeds'].tolist()
 used=1+max((int(x)-15723)//24 for j in range(5) for x in piv['arr_'+str(j)])
 extra=augmented(ids,data,seeds[:used])
 # Every intermediate in augmented is a Python integer. Table entries
 # are reduced modulo P before conversion to fixed width.
 total=0
 for i,d in enumerate([1,1,3,3,2]):
  cols=piv['arr_'+str(i)]
  M=picked(ids,projectors[i],data,extra,cols)
  r=independent_cols(M)
  print('projected rank at least',r,'multiplicity factor',d,flush=True)
  total+=d*r
 assert total==7276 and len(ids)-total==14
 print('PASS image codimension at most 14, matching contact rank at least 14')
if __name__=='__main__':run()
