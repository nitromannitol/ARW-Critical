"""Exact SSM counterexample to partition superadditivity."""
from certificate import *
def network(a,n=5):
    Q=[[(1-a)*int(j==i-1)+a*int(j==i+1) for j in range(n-1)] for i in range(n-1)]
    P=[row+[a*int(i==n-2)] for i,row in enumerate(Q)]+[[a]+[0]*(n-1)]
    return P,Q
if __name__=='__main__':
    for a in [F(1,12),F(1,20)]:
        P,Q=network(a)
        h=stationary(P);u=stationary(Q)+[F(1,2)];v=diff(h,u)
        print('a',a,'heights',fmt(v),'total',sum(v),float(sum(v)))
        if a==F(1,12):assert -576 < 10**9*sum(v)<-575
        assert sum(v)<0
