"""Exact arithmetic certification on all 32 switched signings of the three-cube.

Default execution uses only the standard library and the accompanying rational witnesses.
The integer witnesses are read without modification.
"""
from fractions import Fraction
from pathlib import Path
import json
import sys
D=10000
ROOT=Path(__file__).resolve().parent
edges=[(x,x^(1<<i),i) for x in range(8) for i in range(3) if x<x^(1<<i)]
free=[(x,y) for x,y,_ in edges if x!=(y&(y-1))]
def sgn(mask,x,y):
    e=tuple(sorted((x,y)))
    return -1 if e in free and (mask>>free.index(e))&1 else 1
def relation(mask,i,j):
    signs={sgn(mask,x,x^1<<i)*sgn(mask,x^(1<<i),x^(1<<i)^(1<<j))*
           sgn(mask,x^(1<<j),x^(1<<i)^(1<<j))*sgn(mask,x,x^(1<<j)) for x in range(8)}
    return next(iter(signs)) if len(signs)==1 else 0
def kind(mask):
    relations=[relation(mask,i,j) for i,j in [(0,1),(0,2),(1,2)]]
    if relations.count(1)==3: return 'commuting'
    if relations.count(1)==2 and relations.count(-1)==1: return 'one-anticommuting-pair'
    return 'strict'
def cholpositive(M):
    """Positive pivots in exact LDL factorization of real symmetric matrix."""
    A=[list(map(Fraction,row)) for row in M]
    assert all(A[i][j]==A[j][i] for i in range(len(A)) for j in range(len(A)))
    pivots=[]
    for j in range(len(A)):
        q=A[j][j];assert q>0;pivots.append(q)
        for u in range(j+1,len(A)):
            for v in range(u,len(A)):
                A[u][v]-=A[u][j]*A[v][j]/q
                A[v][u]=A[u][v]
    return min(pivots)
def main():
    data=json.loads((ROOT/'real-sign-witnesses.json').read_text())
    groups={k:[m for m in range(32) if kind(m)==k] for k in ['commuting','one-anticommuting-pair','strict']}
    assert set(map(int,data))==set(groups['strict'])
    assert list(map(len,groups.values()))==[1,3,28]
    lower=100.
    for mask in groups['strict']:
        T=data[str(mask)]
        assert len(T)==8 and all(len(a)==8 for a in T)
        assert all(T[i][i]==D for i in range(8))
        C=[[Fraction(x,D) for x in row] for row in T]
        # At K=5, 8[(1−5/2)I+(5/2) sum S_i/3] has diagonal −12 and edges ±20/3.
        B=[[Fraction(-12 if x==y else 0) for y in range(8)] for x in range(8)]
        for x,y,i in edges: B[x][y]=B[y][x]=Fraction(20*sgn(mask,x,y),3)
        lower=min(lower,float(cholpositive(C)),float(cholpositive([[C[x][y]-B[x][y] for y in range(8)] for x in range(8)])))
    print('cube cycle rank:',len(free),'gauges:',2**len(free))
    print('commuting masks:',groups['commuting'])
    print('one-anticommuting-pair masks:',groups['one-anticommuting-pair'])
    print('strict real rational correlation matrix certificates at K=5:',len(groups['strict']))
    print('smallest of the exact rational positive pivots, rounded:',format(lower,'.6g'))
    print('PASS exhaustive finite reduction and rational inequalities.')
if __name__=='__main__': main()
