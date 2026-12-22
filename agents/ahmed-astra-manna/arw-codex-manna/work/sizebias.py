"""Check the one-addition identity for the marked exit counts at the original network."""
from returns import *
import scipy.sparse as sp,scipy.sparse.linalg as sl
from backward import build
from collections import defaultdict
sys.path.insert(0,'inputs/round2-fable')
from engine import Net
def check(Q,b,c,r):
    n=len(Q);h=G(Q)@c;p=h@b;B=rule(r)[0];q=pi(Q,r)
    tt=np.divide(c,1-Q.sum(1),out=np.zeros_like(c),where=c>0)
    if r=='ARW':
        N=Net(Q,rule(r))
        init=defaultdict(float)
        for s,v in q.items():
            for i in np.flatnonzero(b):
                for st,pr in N.add_init(s,i).items():init[st]+=b[i]*pr*v
        # Sum all marked exits after splitting each sink probability c_i vs k_i-c_i.
        st,x0,fr,to,pr,tags=N._explore(init)
        x=np.zeros(len(st))
        for i,y in x0.items():x[i]+=y
        cmark=np.array([int(j==n) for i,j in tags]);src=np.array([i for i,j in tags])
        ab=np.array([i for i,s in enumerate(st) if sum(s[1])==0]);hs=[st[i][0] for i in ab]
    else:
        x,hs,ab,to,fr,pr,src,cmark=build(Q,r,q,np.eye(n,dtype=int))
        x=x@b
    def get(k):
        ok=cmark>=k;v=tt[src[ok]];l=cmark[ok]
        w=pr[ok]*math.comb(l,k)*v**k*(1-v)**(l-k)
        return sp.csc_matrix((w,(to[ok],fr[ok])),shape=(len(x),)*2)
    lu=sl.splu(sp.identity(len(x),format='csc')-get(0))
    tm=[get(k) for k in range(1,max(cmark)+1)]
    Y=[lu.solve(x)];goal=p*marks(q,h);got=np.zeros(len(goal))
    for k in range(1,n*B+2):
        a=lu.solve(sum(T@u for T,u in zip(tm,Y[::-1])))
        Y.append(a)
        for i,s in zip(ab,hs):
            if a[i]>0:
                v=marks({tuple(s):a[i]},h)
                for j in range(k):got[j:j+len(v)]+=v
    print('p %.9g max error %.4g'%(p,max(abs(got-goal))))
    assert max(abs(got-goal))<1.e-10
if __name__=='__main__':
    for T,P,U,r,Q in allcases():
        if len(P)>len(Q):
            i=next(x for x in range(len(P)) if x not in U)
            R=P.copy();R[:,i]=0
            print(T,r,end=' ');check(R,np.eye(len(P))[i],P[:,i],r)
        else:
            for i in np.where((P-Q).sum(1)>0)[0]:
                R=P.copy();R[i]=Q[i];v=P[i]-Q[i]
                print(T,r,i,end=' ');check(R,v/sum(v),np.eye(len(P))[i]*sum(v),r)
    print('one site',end=' ');check(np.zeros((1,1)),np.ones(1),np.array([.5]),'SSM')
