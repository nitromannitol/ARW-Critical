"""Detailed-balance example, equal vertex weights across kernels, different degrees across sites."""
from certificate import *
def paths(n,a):
    s=1-a
    Q=[[s*int(i==j+1)+a*int(j==i+1) for j in range(n)] for i in range(n)]
    P=[row[:] for row in Q]
    P[-1][0]=a
    P[0][-1]=a*(a/s)**(n-1)
    return Q,P
def verify(n,a):
    Q,P=paths(n,a)
    d=[(a/(1-a))**i for i in range(n)]
    assert all(sum(x)<=1 for x in P)
    assert all(d[i]*T[i][j]==d[j]*T[j][i] for i in range(n) for j in range(n) for T in [P,Q])
    v=diff(stationary(P),stationary(Q))
    g=solve(tr(identminus(Q)),v)
    print('reversible edge',n,a,P[0][-1],fmt(v),'potential',fmt(g),'sum',float(sum(v)))
    assert g[0]<0
if __name__=='__main__':
    verify(4,F(1,20))
    verify(5,F(1,12))
