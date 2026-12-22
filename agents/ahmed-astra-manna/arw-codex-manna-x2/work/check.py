"""Use ~/opt/anaconda3/bin/python3 -B after compiling inputs/solvers/stat.c to work/stat."""
import sys, numpy as np, itertools
sys.path[:0]=['inputs/solvers','inputs/round2-fable']
import lib
lib.EXE='work/stat'
def G(P):return np.linalg.inv(np.eye(len(P))-P)
def law(P,r=2):
    return lib.run(P, ('thr',r) if type(r)==int else r, hb=19)
def mean(p):return np.array(list(p.values()))@np.array(list(p))
def marks(p,h):
    # independent completion by a killed walk from each chip
    g=np.zeros(1+max(map(sum,p)))
    hs=[[np.array([1.])] for _ in h]
    for x,w in p.items():
        f=np.array([w])
        for i,t in enumerate(x):
            while t>=len(hs[i]):hs[i].append(np.convolve(hs[i][-1],[1-h[i],h[i]]))
            if t:f=np.convolve(f,hs[i][t])
        g[:len(f)]+=f
    return g
def tails(p,h):return marks(p,h)[::-1].cumsum()[::-1][1:]
def cases():
    W=np.array([[0.,1,0],[1,0,10],[0,10,0]])
    P=W/(W.sum(1)+[.01,.01,.1])[:,None]
    yield 'interval',lib.path(8),list(range(7)),2,None
    for name,r in [('path2',2),('path3',3),('ARW',lib.ARW(.5))]:
        yield name,P,[1,2],r,None
    N=np.array([[0,.24,.04],[.002,0,.66],[.013,.987,0]])
    yield 'count',N,[1,2],2,None
    yield 'coupling',np.array([[0,.9518154193,.04776092831],[.6237691888,0,8.298544e-5],[.001133374747,.3676973242,0]]),[0,1],2,None
    yield 'edge',np.array([[0,.968],[.999,0]]),[0,1],2,np.array([[0,.967],[.996,0]])
    T=np.zeros((4,4));T[:3,:3]=W;T[2,3]=T[3,2]=.03
    yield 'rev4*',T/(T.sum(1)+[.01,.01,.07,.17])[:,None],[1,2,3],2,None
    T=np.zeros((5,5));T[:3,:3]=P;T[2,3]=.002;T[3,4]=.3;T[4,1]=.05
    yield 'asym5*',T,[1,2,3,4],2,None
    # examples from arw-codex-manna
    for n,a in [(4,1/8),(5,1/12)]:
        T=np.zeros((n,n));T[:n-1,:n-1]=np.diag([1-a]*(n-2),-1)+np.diag([a]*(n-2),1)
        T[n-2,n-1]=T[n-1,0]=a
        yield 'directed%d'%n,T,list(range(n-1)),2,None
    yield 'revC',np.array([[0,.5,0,0],[.1,0,7/8,0],[0,.998,0,.002],[0,0,1,0]]),[0,1,2],2,None
    q=np.diag([.95]*3,-1)+np.diag([.05]*3,1);t=q.copy();t[0,3]=1/137180;t[3,0]=.05
    yield 'revEdge',t,list(range(4)),2,q
def streams(P,U,Q):
    if Q is None:
        q=lib.restrict(P,U)
        c=P[U,:].sum(1)-q.sum(1)
        yield q,P,c
    else:
        q=Q.copy()
        for i in range(len(P)):
            t=q.copy();t[i]=P[i]
            if np.any(t>q):yield q,t,(t-q).sum(1)
            q=t
def compare(p,q,h):
    t=tails(q,h)-tails(p,h)
    return t.min(), t.sum(), t[0]
if __name__=='__main__':
    for name,P,U,r,Q in cases():
        q=lib.restrict(P,U) if Q is None else Q
        p=law(q,r);y=lib.marg(law(P,r),U)
        d=mean(y)-mean(p)
        print('%-10s hmin %.9g hmax %.9g Mmin %.9g total %.9g nonempty %.9g'%(name,d.min(),d.max(),min(d@G(q)),d.sum(),p.get((0,)*len(U),0)-y.get((0,)*len(U),0)))
        for s,t,c in streams(P,U,Q):
            h=G(s)@c
            print(' marks: min tail %.11g gain %.11g first %.11g'%compare(law(s,r),lib.marg(law(t,r),U),h))
    print('input', [lib.stab(np.zeros((1,1)),lib.B1(1,0),[h],hb=10) for h in (1,2)])
