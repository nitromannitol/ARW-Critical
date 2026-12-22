from itertools import product, combinations
from fractions import Fraction as F
def solve(A,b):
    n=len(A)
    T=[list(map(F,r))+[F(v)] for r,v in zip(A,b)]
    for i in range(n):
        t=next(t for t in range(i,n) if T[t][i])
        T[t],T[i]=T[i],T[t]
        T[i]=[v/T[i][i] for v in T[i]]
        for j in range(n):
            if i!=j:
                T[j]=[x-y*T[j][i] for x,y in zip(T[j],T[i])]
    x=[r[-1] for r in T]
    assert all(sum(u*v for u,v in zip(z,x))==y for z,y in zip(A,b))
    return x
def sub(P,A):
    return [[P[i][j] for j in A] for i in A]
def l(P,s=None):
    if not s:s=[0]*len(P)
    return [[(1-2*s[i])*(i==j)-p for j,p in enumerate(row)] for i,row in enumerate(P)]
def mul(x):
    z=F(1)
    for y in x:z*=y
    return z
def means(P):
    n=len(P)
    states=list(product((0,1),repeat=n))
    k=[1-sum(r) for r in P]
    roots=[solve(l(P,s),k) for s in states]
    H=[[mul(z[i] for i in range(n) if s[i]) for s in states] for z in roots]
    p=solve(H,[1]+[0]*(len(states)-1))
    assert min(p)>=0 and sum(p)==1
    return [sum(v*x[i] for x,v in zip(states,p)) for i in range(n)]
def check(P):
    n=len(P)
    sets=[z for i in range(1,n+1) for z in combinations(range(n),i)]
    m={z:means(sub(P,z)) for z in sets}
    test=[]
    for A in sets:
        for B in sets:
            if set(A)<set(B):
                d=[m[B][B.index(a)]-m[A][i] for i,a in enumerate(A)]
                g=solve(l(sub(P,A)),d)
                assert min(g)>=0
                if len(B)>1 and all(P[B[i]][B[i+1]]>0 for i in range(len(B)-1)):
                    assert min(g)>F(1,10000)
                assert sum(d)>=0
                test.extend(g)
    print(len(test),'entries of M, negatives',sum(x<0 for x in test),
          'min positive',float(min(v for v in test if v>0)))
    return m[tuple(range(n))]
def val(P,x):
    A=[a for a in range(len(P)) if a!=x]
    Q=[[P[i][j]+P[i][x]*P[x][j]/(1-P[x][x]) for j in A] for i in A]
    m=means(P)
    for i,v in zip(A,means(Q)):m[i]-=v
    L=l(P)
    B=list(zip(*L))
    d=solve(B,m)
    G=solve(B,[int(i==x) for i in range(len(P))])
    return [[2*(g-f) for g,f in zip(G,d)], [2*f-g for g,f in zip(G,d)]]
for P,x,a,i,j,s in [
 ([[0,98,0],[32,0,8],[0,86,0]],0,1,1,2,1),
 ([[42,37,0],[1,1,78],[0,97,2]],0,0,0,2,1)]:
    P=[[F(c,100) for c in row] for row in P]
    assert max(map(sum,P))<1
    m=val(P,x)[a][s]
    E=[r[:] for r in P]
    E[j][i]+=F(1,1000)
    d=val(E,x)[a][s]-m
    for z in [100,1000]:
        T=[r+[F(j==b,z)] for b,r in enumerate(P)]
        T.append([F(i==b,z) for b in range(len(P)+1)])
        assert max(map(sum,T))<=1
        y=val(T,x)[a][s]-m
        print(x,a,i,j,s,z,float(d),float(y),float(y*z*z))
        if z==100:print('difference',y)
