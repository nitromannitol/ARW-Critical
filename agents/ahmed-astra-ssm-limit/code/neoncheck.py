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
# rounded example in arw-codex-manna/work/checkloc.py, zero-based
P=[[F(v,10000) for v in r] for r in [[0,9980,0,19],[8739,0,0,0],[2,3,0,9994],[6262,0,113,0]]]
def C(P):
    G=solve(l(P),[1]+[0]*(len(P)-1))[0]
    return (1-means(P)[0])/G
u=C(P)
for z in [4,5,6,7]:
    D=F(1,10**z)
    Q=[r[:] for r in P];Q[2][3]+=D
    assert max(map(sum,Q))<=1
    v=C(Q)
    T=[r+[D*(i==2)] for i,r in enumerate(P)]
    T.append([0,0,0,F(1,1000),0])
    m=C(T)
    print(z,float(u),float((v-u)/D),float((m-u)*1000/D),flush=True)
    assert v>u and m>u and (m-u)*1000/D>F(37,10**8)
