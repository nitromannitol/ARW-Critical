"""Exact independent checks using full topplings, no character equations.
Uses networks from arw-codex-manna/results/feedback.tex."""
from itertools import product
from fractions import Fraction as F
from collections import defaultdict
def solve(M,b):
    d=[list(map(F,row))+[F(y)] for row,y in zip(M,b)]
    n=len(d)
    for i in range(n):
        j=next(j for j in range(i,n) if d[j][i])
        d[i],d[j]=d[j],d[i]
        p=d[i][i]
        d[i]=[a/p for a in d[i]]
        for j in range(n):
            if i!=j and d[j][i]:
                p=d[j][i];d[j]=[a-p*b for a,b in zip(d[j],d[i])]
    x=[r[-1] for r in d]
    assert all(sum(a*z for a,z in zip(r,x))==y for r,y in zip(M,b))
    return x
def occupation(P,edge=None):
    n=len(P);N=range(n)
    states=[];ix={};T=[];D=[]
    def num(h):
        if h not in ix:ix[h]=len(states);states.append(h)
        return ix[h]
    def jump(i):
        for j,w in enumerate(list(P[i])+[1-sum(P[i])]):
            d=int(edge==(i,j))-int(j==n and edge and edge[0]==i or 0)
            if w or d:yield j,F(w),F(d)
    for t in product((0,1),repeat=n):
        h=list(t)
        def launch(j,b,w,d):
            if j==n:
                k=num(tuple(b))
                T.append((k,-1,w/F(2**n)));D.append((k,-1,d/F(2**n)))
            elif h[j]: launch(j+1,b,w,d)
            else:
                for target,p,dp in jump(j):
                    c=b[:]
                    if target<n:c[target]+=1
                    launch(j+1,c,w*p,d*p+w*dp)
        launch(0,h,F(1),F(0))
    for k,h in enumerate(states):
        if max(h)<2: continue
        i=next(i for i in N if h[i]>=2)
        for j,p,dp in jump(i):
            for l,q,dq in jump(i):
                v=list(h)+[0];v[i]-=2;v[j]+=1;v[l]+=1
                u=num(tuple(v[:-1]))
                T.append((u,k,p*q));D.append((u,k,p*dq+q*dp))
    m=len(states);M=[[F(i==j) for j in range(m)] for i in range(m)]
    b=[F(0)]*m
    for i,j,p in T:
        if j==-1:b[i]+=p
        else:M[i][j]-=p
    x=solve(M,b)
    if edge:
        b=[F(0)]*m
        for i,j,d in D:b[i]+=d*(1 if j==-1 else x[j])
        x=solve(M,b)
    a={h:x[k] for k,h in enumerate(states) if max(h)<2}
    assert sum(a.values())==int(edge is None)
    print('system size',m)
    return a
def mean(a):return [sum(h[i]*p for h,p in a.items()) for i in range(len(next(iter(a))))]
def old(P,n=3):return [r[:n] for r in P[:n]]
def green(Q,v):return solve([[F(i==j)-Q[j][i] for j in range(len(Q))] for i in range(len(Q))],v)
def gap(p,q):return [x-y for x,y in zip(mean(p),mean(q))]
def show(title,x):print(title,x,float(x))
if __name__=='__main__':
    a=F(1,8);b=1-a
    P=[[0,a,0,0],[b,0,a,0],[0,b,0,a],[a,0,0,0]]
    Q=old(P)
    d=gap(occupation(P),occupation(Q))
    v=green(Q,d)[0]
    show('Directed potential',v);show('total',sum(d))
    assert -61<10**6*v<-60 and -34<10**6*sum(d)<-33
    c=-a*green(Q,mean(occupation(Q,(2,0))))[0]
    show('Cov',c);assert c>0
    P=[[0,F(1,2),0,0],[F(1,10),0,F(7,8),0],[0,F(499,500),0,F(1,500)],[0,0,1,0]]
    p=occupation(P);q=occupation(old(P))
    e=p[0,0,0,0]+p[0,0,0,1]-q[0,0,0]
    show('Reversible empty difference',e);assert 31239<e*10**10<31240
    Q=[[F(1,20)*int(j==i+1)+F(19,20)*int(j==i-1) for j in range(4)] for i in range(4)]
    R=[r[:] for r in Q];R[3][0]=F(1,20);R[0][3]=F(1,137180)
    d=gap(occupation(R),occupation(Q));v=green(Q,d)[0]
    show('Reversible edge total',sum(d));show('Reversible edge potential',v)
    assert -698<10**9*sum(d)<-697 and -1127<10**9*v<-1126
