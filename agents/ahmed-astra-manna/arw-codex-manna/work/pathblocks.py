"""Finite checks of the two-ended covering argument on every simple path.
Use the C solver to average exact hitting probabilities in the two pieces.
The chance of coverage is computed by growing both sides until they meet.
For fixed initial heights, empty activity beyond a site is tested in a prefix
killed on exiting to the other side, keeping the arrival to that side marked.
"""
from pathmass import *
from returnchains import Net
from collections import defaultdict
def hit(P,r):
    # at least one input from the left reaches the rightmost site
    if len(P)==1:return {(i,):1. for i in range(rule(r)[0]+1)}
    A=P[:-1,:-1]
    N=Net(A,rule(r))
    y={}
    if len(P)==2:
        for z in N.stable:
            y[z]=sum(rule(r)[1][z[0]][l]*(1-(1-P[0,1])**(1+z[0]-l)) for l in range(rule(r)[0]+1))
    else:
        # mark a jump into the rightmost site by adding it as a passive site,
        # probability of no such jump is independent of its dynamics
        # use the marked submatrix of the exploration
        for z in N.stable:
            ini=N.add_init(z,0)
            states,x,rows,cols,v,tags=N._explore(ini)
            A0=np.eye(len(states))
            for i,j,u,(a,b) in zip(rows,cols,v,tags):
                if b==len(A):u*=1-P[a,-1]/N.Ps[a]
                A0[i,j]-=u
            rhs=np.array([sum(t)==0 for h,t in states],float)
            prob=np.linalg.solve(A0,rhs)
            y[z]=1-sum(w*prob[i] for i,w in x.items())
    return {z+(i,):w for z,w in y.items() for i in range(rule(r)[0]+1)}
def block(P,r):
    n=len(P)
    q=pi(P,r);detP=det(P)
    upper=checked=0.
    for j in range(1,n):
        U=P[:j,:j];V=P[j:,j:][::-1,::-1]
        left=hit(U,r);right=hit(V,r)
        w=sum(m*left[z[:j]]*right[z[j:][::-1]] for z,m in q.items())*detP
        s=np.prod(np.diag(U,1))*np.prod(np.diag(V,1))
        assert w<=s+1.e-9
        checked+=w;upper+=s
    return checked/max(upper,1.e-20)
def runblocks(name,P,r):
    R=[]
    for i in range(len(P)):
        for A,w in allpaths(P,i):
            if not 2<=len(A)<=4:continue
            T=restrict(P,A);T=np.triu(np.tril(T,1),-1);np.fill_diagonal(T,0.)
            R.append(block(T,r))
    print(name,r,len(R),'max ratio %.6g'%max(R or [0.]),flush=True)
if __name__=='__main__':
    for name,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases(),[('one',np.zeros((1,1)),[0],'SSM',np.zeros((1,1)))]):
        runblocks(name,P,r);runblocks(name+'-small',Q,r)
