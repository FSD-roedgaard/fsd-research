"""Unnormalized integer audit of the signed bases in Section 3. Standard library."""
if not __debug__: raise SystemExit("Run without -O.")
def product(A,B):
    out={}
    byrow={}
    for (j,k),x in B.items(): byrow.setdefault(j,[]).append((k,x))
    for (i,j),x in A.items():
        for k,y in byrow.get(j,[]):out[i,k]=out.get((i,k),0)+x*y
    return {k:v for k,v in out.items() if v}
def sign(s): return -1 if bin(s).count('1')%2 else 1
for n in range(2,8):
    E=[s for s in range(1<<n) if sign(s)==1]
    O=[s for s in range(1<<n) if sign(s)==-1]
    Id={(x,x):n for x in E}
    W={(x^(1<<i),x):sign(x&((1<<i)-1)) for x in O for i in range(n)}
    T={(y,x):v for (x,y),v in W.items()}
    assert product(W,T)==Id
    assert product(T,W)=={(x,x):n for x in O}
    for i in range(n):
        B=product({(x,y):v*sign(y&(1<<i)) for (x,y),v in W.items()},T)
        for x in E:B[x,x]=B.get((x,x),0)+n*sign(x&(1<<i))
        assert product(B,B)=={(x,x):4*n*(n-1) for x in E}
    print('n =',n,'dimension =',len(E),'both Gram identities and',n,'signed squares PASS')
