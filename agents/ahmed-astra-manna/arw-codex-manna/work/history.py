"""Check the marked count before and after a stationary reverse step by
a forward absorption solve. Also check the entire terminal law."""
from returns import *
from collections import defaultdict
from backward import build
import scipy.sparse as sp, scipy.sparse.linalg as sl
sys.path.insert(0,'inputs/round2-fable')
from engine import Net
def step(P,a,c,r):
    p=pi(P,r)
    n=len(P);g=G(P);B=rule(r)[0];h=g@c;M=B*n+1
    b=np.zeros(n);b[a]=1.
    u=np.divide(c,1.-P.sum(1),out=np.zeros_like(c),where=c>0)
    # Start from stationarity, reconstruct from the end by a forward absorption solve.
    # The completion identity holds for any initial height. Stationarity also checks the final law.
    if r=='ARW':
        N=Net(P,rule(r))
        init=defaultdict(float)
        for s,v in p.items():
            for st,pr in N.add_init(s,a).items():init[st]+=pr*v
        st,x0,fr,to,pr,tags=N._explore(init)
        x=np.zeros(len(st))
        for i,y in x0.items():x[i]=y
        cmark=np.array([int(j==n) for i,j in tags]);src=np.array([i for i,j in tags])
        ab=np.array([i for i,s in enumerate(st) if sum(s[1])==0]);hs=[st[i][0] for i in ab]
    else:
        x,hs,ab,to,fr,pr,src,cmark=build(P,r,p,np.eye(n,dtype=int))
        x=x[:,a]
    def get(k):
        ok=cmark>=k;v=u[src[ok]];l=cmark[ok]
        w=pr[ok]*math.comb(l,k)*v**k*(1-v)**(l-k)
        return sp.csc_matrix((w,(to[ok],fr[ok])),shape=(len(x),)*2)
    lu=sl.splu(sp.identity(len(x),format='csc')-get(0))
    tm=[get(k) for k in range(1,max(cmark)+1)]
    goal=np.convolve(marks(p,h),[1-h[a],h[a]])
    got=np.zeros_like(goal);Y=[]
    fin=defaultdict(float);U=np.zeros((M+1,M+1))
    for k in range(M+1):
        Y.append(lu.solve(x if k==0 else sum(T@z for T,z in zip(tm,Y[::-1]))))
        for i,s in zip(ab,hs):
            v=Y[-1][i]
            if v<=0:continue
            z=marks({tuple(s):v},h)
            fin[tuple(s)]+=v
            got[k:k+len(z)]+=z
            U[:len(z),k]+=z
    err=max(abs(got-goal).max(),max(abs(fin[s]-p[s]) for s in p))
    # If the avalanche has no returned exits and the continuing walks make none
    # either, the total prefix length in that color is zero.
    print('start',a,'marked pgf and terminal law error %.5g, mean backward increment %.9g, zero probability %.9g'%(err,U.sum(0)@np.arange(M+1),U[0,0]))
    assert err<1.e-10
if __name__=='__main__':
    for T,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases()):
        c=1-Q.sum(1)
        c=np.maximum(c,0)*np.linspace(.9,.15,len(c))
        print(T,r,end=' ');step(Q,len(Q)-1,c,r)
    print('one',end=' ');step(np.zeros((1,1)),0,np.ones(1),'SSM')
