from fractions import Fraction as R
import itertools
def solve(M,r):
    A=[list(row)+[a] for row,a in zip(M,r)]
    for j in range(len(A)):
        i=next(i for i in range(j,len(A)) if A[i][j])
        A[i],A[j]=A[j],A[i]
        A[j]=[x/A[j][j] for x in A[j]]
        for i in range(len(A)):
            if i!=j:
                A[i]=[x-A[i][j]*y for x,y in zip(A[i],A[j])]
    return [row[-1] for row in A]
def data(P,h=None,p=None):
    n=len(P)
    H=list(itertools.product([0,1],repeat=n))
    k=[1-sum(row) for row in P]
    F=[]; r=[]
    for B in H:
        D=[R(1-2*b) for b in B]
        z=solve([[R(i==j)-D[i]*P[i][j] for j in range(n)] for i in range(n)],[k[i]*D[i] for i in range(n)])
        assert all(abs(x)<=1 for x in z)
        row=[R(1) for state in H]
        for j,state in enumerate(H):
            for i in range(n):
                if state[i]:row[j]*=z[i]
        F.append(row)
        if h is not None:
            a=sum(q*b for q,b in zip(row,p))
            for i,c in enumerate(h):a*=z[i]**c
            r.append(a)
        else:r.append(R(not any(B)))
    pi=solve(F,r)
    assert min(pi)>=0 and sum(pi)==1
    return H,pi
def check(P,h,w):
    n=len(P)-1
    H,p=data(P)
    q=[a+b for a,b in zip(p[::2],p[1::2])]
    A=[row[:n] for row in P[:n]]
    H,r=data(A,h,q)
    g=solve([[R(i==j)-A[i][j] for j in range(n)] for i in range(n)],[R(i==w) for i in range(n)])
    J=sum((a-b)*sum(gi*c for gi,c in zip(g,eta)) for a,b,eta in zip(q,r,H))
    ref=sum(a*b for a,b in zip(h,g))
    print('reference',ref,'excess',J,float(J))
if __name__=='__main__':
    P=[[R(c,20)for c in row] for row in [[0,18,1,0],[18,0,0,1],[1,0,0,0],[10,0,0,0]]]
    check(P,[0,0,1],0)
