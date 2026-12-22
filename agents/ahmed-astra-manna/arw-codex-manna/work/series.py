"""Formal Taylor series around the left-moving path using exact rational linear equations."""
from certificate import *
def plus(x,y):return [a+b for a,b in zip(x,y)]
def prodseries(x,y):
    return [sum(x[j]*y[k-j] for j in range(k+1)) for k in range(len(x))]
def expand(A,B,d):
    # P=A+tB, z=diag(s)(1-P(1-z))
    n=len(A)
    hs=list(product((0,1),repeat=n));Rs=[[] for _ in range(d+1)]
    for s in product((1,-1),repeat=n):
        M=identminus(A,s)
        z=[solve(M,[si*(1-sum(row)) for si,row in zip(s,A)])]
        for k in range(1,d+1):
            rhs=vec(B,diff(z[-1],[int(k==1)]*n))
            z.append(solve(M,[si*ri for si,ri in zip(s,rhs)]))
        cols=[]
        for h in hs:
            v=[1]+[0]*d
            for i,row in enumerate(tr(z)):
                if h[i]:v=prodseries(v,row)
            cols.append(v)
        for R,c in zip(Rs,tr(cols)): R.append(c)
    p=[solve(Rs[0],[1]+[0]*(len(hs)-1))]
    for k in range(1,d+1):
        q=[0]*len(hs)
        for j in range(1,k+1): q=diff(q,vec(Rs[j],p[k-j]))
        p.append(solve(Rs[0],q))
    return [vec(tr(hs),r) for r in p]
def show(a):
    for row in a:print(*map(str,row))
def main():
    d=6
    A=[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,0,0]]
    B=[[0,1,0,0],[-1,0,1,0],[0,-1,0,1],[1,0,0,0]]
    C=[row[:3] for row in A[:3]];D=[row[:3] for row in B[:3]];E=[row[:] for row in D];E[2][0]=1
    U=expand(C,D,d)
    for X,Y in [(A,B),(C,E)]:
        m=expand(X,Y,d)
        dm=[diff(v,u) for v,u in zip(m,U)]
        g=[]
        for v in dm:g.append(solve(tr(identminus(C)),plus(v,vec(tr(D),g[-1]) if g else [0,0,0])))
        print('n =',len(X),'rows are degrees 0 through',d,'cols are change of means, total, potential')
        show([v+[sum(v)]+w for v,w in zip(dm,g)])
if __name__=='__main__':main()
