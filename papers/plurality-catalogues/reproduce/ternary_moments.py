from itertools import permutations
from math import comb 
from functools import lru_cache
from fractions import Fraction as F
def modes(k,n):
 m,d=divmod(n,3); M=[m+int(i<d) for i in range(3)]
 return [(a,b,k-a-b) for a in range(k+1) for b in range(k+1-a)
   if all(0<=x<=y for x,y in zip((a,b,k-a-b),M)) and
   all((a,b,k-a-b)[j]>=(a,b,k-a-b)[j+1] for j in range(2) if M[j]==M[j+1])]
def rows(k,d,n,p):
 m=(n-d)//3;M=[m+int(i<d) for i in range(3)]
 res=[1]
 if d:res.append(sum(p[:d]))
 res.append(sum((v-2)*(n-v-2)*comb(c,2) for c,v in zip(p,M)))
 res.append(sum((k-2)*(v-2)*comb(c,2)+(n-2*v)*comb(c,3) for c,v in zip(p,M)))
 res.append((k-3)*sum(comb(c,3) for c in p)-2*sum(comb(c,4) for c in p))
 return res
def target(k,n):
 m,d=divmod(n,3);M=[m+int(i<d) for i in range(3)]
 B=lambda ell,j: F(comb(k,ell)*comb(M[j],ell),comb(n,ell))
 res=[1]
 if d:res.append(sum(B(1,i) for i in range(d)))
 res.append(sum((v-2)*(n-v-2)*B(2,i) for i,v in enumerate(M)))
 res.append(sum((k-2)*(v-2)*B(2,i)+(n-2*v)*B(3,i) for i,v in enumerate(M)))
 res.append(sum((k-3)*B(3,i)-2*B(4,i) for i in range(3)))
 return res
def rho(n):
 m,d=divmod(n,3);M=[m+int(i<d) for i in range(3)]
 return (2-F(sum((n-3)*comb(v,3)-2*comb(v,4) for v in M),comb(n,4)))/3
