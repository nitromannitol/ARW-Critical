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
Q=[[F(p,1000) for p in r] for r in [[0,970,0,0],[970,0,16,0],[0,16,0,982],[0,0,982,0]]]
t=F(999,1000)
P=[[v*t for v in r]for r in Q]
m=check(Q)
u=check(P)
print('P means',[float(x) for x in m])
print('scaled means',[float(x) for x in u])
d=[a-b for a,b in zip(m,u)]
print('first site m(P)-m(tP)',d[0],float(d[0]))
print('potential difference',[float(x) for x in solve(l(P),d)])
assert d[0]<0 and min(solve(l(P),d))>0 and sum(d)>0
def deriv(P):
    n=len(P)
    states=list(product((0,1),repeat=n))
    k=[1-sum(r) for r in P]
    roots=[solve(l(P,s),k) for s in states]
    dr=[solve(l(P,s),[sum(p*(u-1) for p,u in zip(row,z))for row in P]) for s,z in zip(states,roots)]
    H=[[mul(z[i] for i in range(n) if s[i])for s in states] for z in roots]
    dH=[[sum(v[i]*mul(z[j] for j in range(n) if s[j] and i!=j)for i in range(n)if s[i]) for s in states] for z,v in zip(roots,dr)]
    p=solve(H,[1]+[0]*(len(states)-1))
    dp=solve(H,[-sum(b*q for b,q in zip(row,p))for row in dH])
    return [sum(v*x[i] for x,v in zip(states,dp)) for i in range(n)]
v=deriv(Q)
print('retention derivative',[float(x) for x in v])
print('potential at derivative',[float(x)for x in solve(l(Q),v)])
assert -F(166,1000)<v[0]<-F(165,1000) and min(solve(l(Q),v))>113 and sum(v)>0
