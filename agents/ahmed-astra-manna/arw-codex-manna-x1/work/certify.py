"""Direct rational absorbing toppling checks. Matrices from arw-codex-manna; no spectral interpolation."""
from fractions import Fraction as F
from itertools import product
def mat(A,b):
    n=len(A)
    aug=[list(map(F,u))+list(map(F,v)) for u,v in zip(A,b)]
    for j in range(n):
        i=next(i for i in range(j,n) if aug[i][j])
        aug[i],aug[j]=aug[j],aug[i]
        pivot=aug[j][j]
        for l in range(j,len(aug[j])):aug[j][l]/=pivot
        nz=[l for l in range(j+1,len(aug[j])) if aug[j][l]]
        for i in range(n):
            if i==j:continue
            v=aug[i][j]
            if v:
                for l in nz:aug[i][l]-=v*aug[j][l]
                aug[i][j]=0
    return [v[n:] for v in aug]
def avg(a,rows):return [sum(x*y for x,y in zip(a,c)) for c in zip(*rows)]
def tm(A):return list(zip(*A))
def one(A):return [[int(i==j)-v for j,v in enumerate(u)] for i,u in enumerate(A)]
def vec(A,y):return [r[0] for r in mat(A,[[z] for z in y])]
def stab(P,marked=None):
    n=len(P);H=list(product((0,1),repeat=n));states=H.copy(); ix={s:i for i,s in enumerate(H)}
    def sid(s):
        if s not in ix:ix[s]=len(states);states.append(s)
        return ix[s]
    def add(h,j):
        a=list(h);a[j]+=1;return sid(tuple(a))
    n0=len(H)
    init=[[add(h,j) for h in H] for j in range(n)]
    jumps=[]
    for r,h in enumerate(states):
        if r<n0:continue
        i=next(l for l in range(n) if h[l]>=2)
        p=list(P[i])+[1-sum(P[i])]
        for j,k in product(range(n+1),repeat=2):
            prob=p[j]*p[k]
            if not prob:continue
            g=list(h)+[0];g[i]-=2;g[j]+=1;g[k]+=1
            jumps.append((r,sid(tuple(g[:n])),prob,((j==n)+(k==n))*(i==marked)))
    N=len(states);M=[[int(i==j) for j in range(N)] for i in range(N)]
    rhs=[[int(i==j) for j in range(n0)] for i in range(N)]
    for i,j,p,x in jumps:M[i][j]-=p
    sol=mat(M,rhs);assert all(sum(r)==1 for r in sol)
    A=[[sol[t] for t in row] for row in init]
    S=one(tm([[sum(v)/n for v in zip(*row)] for row in zip(*A)]))
    S[-1]=[1]*n0
    law=vec(S,[0]*(n0-1)+[1])
    assert min(law)>=0 and all(avg(law,a)==law for a in A)
    m=avg(law,H)
    print('n',n,'size',N)
    if marked is not None:
        R=[[0]*n0 for i in range(N)]
        for i,j,p,x in jumps:
            if x:R[i]=[y+p*x*z for y,z in zip(R[i],sol[j])]
        B=mat(M,R)
        L=[v[0] for v in mat(one(P),[[int(i==0)] for i in range(n)])]
        pot=[sum(a*b for a,b in zip(row,L)) for row in H]
        X=avg(law,[B[t] for t in init[0]])
        cov=sum(p*(x-y*sum(X)) for p,x,y in zip(pot,X,law))
        assert cov==F(31199905547,49870092480000)
        print('Cov exit and final potential, equal to Cov(J,H)',cov)
    return law,m
def compare(name,Q,P):
    print(name)
    a,x=stab(Q,2 if name=='domain' else None);b,y=stab(P)
    d=[v-u for v,u in zip(y,x)]
    v=vec(tm(one(Q)),d);dt=sum(d)
    e=sum(b[:2**(len(P)-len(Q))])-a[0]
    for label,y in [('old G[0]',v[0]),('total',dt),('empty change',e)]:print(label,y,float(y))
    if name=='domain':assert -61<10**6*v[0]<-60 and -34<10**6*dt<-33
    if name=='revEdge':assert -1127<10**9*v[0]<-1126 and -698<10**9*dt<-697
    if name=='revC':assert 31239<10**10*e<31240
if __name__=='__main__':
    a=F(1,8)
    P=[[0,a,0,0],[1-a,0,a,0],[0,1-a,0,a],[a,0,0,0]]
    compare('domain',[r[:3] for r in P[:3]],P)
    R=[[0,F(1,2),0,0],[F(1,10),0,F(7,8),0],[0,F(499,500),0,F(1,500)],[0,0,1,0]]
    compare('revC',[r[:3] for r in R[:3]],R)
    Q=[[F(1,20) if j-i==1 else F(19,20) if i-j==1 else 0 for j in range(4)] for i in range(4)]
    P=[r[:] for r in Q];P[3][0]=F(1,20);P[0][3]=F(1,137180)
    compare('revEdge',Q,P)
