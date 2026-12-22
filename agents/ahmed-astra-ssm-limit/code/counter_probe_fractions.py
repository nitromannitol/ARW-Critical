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
def mean0(P,n,z):
    P=[[R(x,100) for x in row[:n]] for row in P[:n]]
    heights=list(itertools.product([0,1],repeat=n))
    k=[1-sum(row) for row in P]
    F=[]
    for U in heights:
        D=[z if j==0 and b else R(1-2*b) for j,b in enumerate(U)]
        t=solve([[R(i==j)-P[i][j]*D[j] for j in range(n)] for i in range(n)],k)
        v=[(1-2*b)*a for b,a in zip(U,t)]
        row=[]
        for h in heights:
            q=R(1)
            for l,b in enumerate(h):
                if b:q*=v[l]
            row.append(q)
        F.append(row)
    pi=solve(F,[R(i==0) for i in range(len(F))])
    assert min(pi)>0 and sum(pi)==1
    return sum(w for w,h in zip(pi,heights) if h[0])
P=[[0,15,0,0],[96,0,4,0],[0,90,0,8],[0,0,85,0]]
for z in [R(0),R(1,2)]:
    a=mean0(P,3,z)
    b=mean0(P,4,z)
    print(z,a,b,b-a,float(b-a))
