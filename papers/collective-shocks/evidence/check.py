"""Exact finite checks for the forest formulas. Requires Python 3.9+."""
from fractions import Fraction as R
from itertools import product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Assertions are required. Remove -O and unset PYTHONOPTIMIZE.")

def solve(rows):
    for j in range(len(rows)):
        pivot=rows[j][j]
        rows[j]=[q/pivot for q in rows[j]]
        for i,row in enumerate(rows):
            if i!=j: rows[i]=[y-row[j]*z for y,z in zip(row,rows[j])]
    return [row[-1] for row in rows]

def forest():
    # All weighted choices of outgoing edges except for roots. Destination 0 = loss.
    cases=0
    for n in range(2,7):
        w={i:{i-1:R(1)} for i in range(1,n+1)}
        for i in w:
            if i<n: w[i][i+1]=R(3,2)
        w[n][0]=R(1,13); w[1][n]=w[1].get(n,0)+R(1,17)
        def forests(roots,src,goal):
            ids=[i for i in w if i not in roots]; total=R(0)
            for values in product(*[w[i] for i in ids]):
                choices=dict(zip(ids,values))
                mass=R(1)
                for i in ids:
                    mass*=w[i][choices[i]]
                for j in ids:
                    v=j
                    for _ in ids:
                        if v in roots: break
                        v=choices[v]
                    if v not in roots or (j==src and v!=goal): break
                else:
                    if src not in roots or src==goal: total+=mass
            return total
        def matrix():
            return [[sum(w[i].values())*int(i==j)-w[i].get(j,0) for j in w]+[R(1)] for i in w]
        z=forests({0},0,0)
        exact=solve(matrix())
        for x in w:
            assert sum(forests({0,i},x,i) for i in w)/z==exact[x-1]
            cases+=1
        for i in w: w[i][-1]=R(1,9)
        h=solve([r[:-1]+[w[i].get(0,R(0))] for i,r in zip(w,matrix())])
        z=forests({0,-1},0,0)
        for x in w:
            assert forests({0,-1},x,0)/z==h[x-1]
            cases+=1
    print('forest identity tests',cases)

def diagonals():
    gen=Random(25683);count=0
    for n in range(2,13):
        for _ in range(10):
            b=[R(gen.randint(1,8),gen.randint(1,8)) for i in range(n)]
            q=[[R(gen.randint(int(i==j-1),6),gen.randint(1,8)) for i in range(j)] for j in range(n+1)]
            P=[[R(i==j) for j in range(n+1)] for i in range(n+1)]
            for i in range(n-1,-1,-1):
                for j in range(i+1,n+1):
                    P[i][j]=sum(sum(q[l][:i+1])*P[l][j]/b[i] for l in range(i+1,j+1))
            for i in range(1,n+1):
                rows=[]
                for j in range(1,n+1):
                    row=[R(0)]*n
                    row[j-1]=sum(q[j])
                    for l in range(1,j):row[l-1]=-q[j][l]
                    if j<n:row[j-1]+=b[j];row[j]=-b[j]
                    rows.append(row+[R(j==i)])
                expected=solve(rows)[i-1]
                v=P[i][n]*sum(P[0][k]/b[k] for k in range(i))/P[0][n]
                assert v==expected
                count+=1
    print('diagonal reconstruction',count)

def audit(m):
    edges = []
    for i in range(1,m+1):
        a = 2*i-1
        down = [(0,2)] if i == 1 else [(a-2,1),(a-1,1)]
        up = [] if i == m else [(a+2,2)]
        for peer in (a+1,a):
            edges.append(down + up + [(peer,1)])
    def tally(root):
        choices = [[(j,1)] if j == root else row
                   for j,row in enumerate(edges,1)]
        total = best = 0
        for assignment in product(*choices):
            succ = [0]+[v for v,w in assignment]
            def end(j):
                for _ in range(2*m):
                    if j in (0,root):
                        break
                    j = succ[j]
                return j
            if root and end(2*m-1) != root:
                continue
            if any(end(j) not in (0, root) for j in range(1,2*m+1)):
                continue
            w = prod(w for v,w in assignment)
            total += w
            best = max(best,w)
        return total,best
    t,b = tally(0)
    data = [tally(i) for i in range(1,2*m+1)]
    u,v = sum(x for x,_ in data),max(y for _,y in data)
    assert (b,v) == (2**m,2**(2*m-2))
    assert R(u,t) == R(m*(m+1),4)
    print(m,t,b,u,v)


if __name__ == '__main__':
    forest()
    diagonals()
    print("levels, tree sum, tree maximum, mean numerator sum, numerator maximum")
    for m in (2, 3, 4):
        audit(m)
    print("PASS")
