import numpy as np,sys
sys.path.insert(0,'inputs/solvers')
import lib
lib.EXE='work/stat'
sys.path.insert(0,'inputs/round2-fable')
from engine import Net,rule
def tests():
    a=1/8
    d=1/20
    x=lib.path(8)
    y=np.array([[0,1,0],[1,0,10],[0,10,0]])/np.array([1.01,11.01,10.1])[:,None]
    yield 'interval', x, list(range(7)),2,None
    for k in (2,3,0):
        yield 'weighted'+str(k),y,[1,2],k,None
    F=np.array([[0,.24,.04],[.002,0,.66],[.013,.987,0]])
    yield 'count',F,[1,2],2,None
    yield 'edge',np.array([[0,.968],[.999,0]]),[0,1],2,np.array([[0,.967],[.996,0]])
    yield 'Opus',np.array([[0,.9518154193,.04776092831],[.6237691888,0,8.298544e-5],[.001133374747,.3676973242,0]]),[0,1],2,None
    yield 'nested4',np.array([[0,1.,0,0],[1.,0,10.,0],[0,10,0,.01],[0,0,.01,0]])/np.array([1.01,11.01,10.1,1])[:,None],[1,2,3],2,None
    z=np.zeros((5,5));z[:3,:3]=F;z[1,3]=.001;z[3,4]=.8;z[4,2]=.01
    yield 'nested5',z,[1,2,3,4],2,None
    yield 'directed',np.array([[0,a,0,0],[1-a,0,a,0],[0,1-a,0,a],[a,0,0,0]]),[0,1,2],2,None
    yield 'revC',np.array([[0,.5,0,0],[.1,0,7/8,0],[0,.998,0,.002],[0,0,1.,0]]),[0,1,2],2,None
    r=np.diag([1-d]*3,-1)+np.diag([d]*3,1);s=r.copy();s[0,3]=1/137180;s[3,0]=d
    yield 'revEdge',s,list(range(4)),2,r
def pair(p,U,t):
    return lib.restrict(p,U) if t is None else t
def law(p,k):
    return lib.run(p,('thr',k) if k else lib.ARW(.5),hb=18)
def mn(l):
    return np.array(list(l.values()))@np.array(list(l))
def G(p):
    return np.linalg.inv(np.eye(len(p))-p)
def product(p,k):
    import itertools
    h=k or 2
    return dict((s,h**(-len(p))) for s in itertools.product(range(h),repeat=len(p)))
if __name__=='__main__':
    for name,p,U,k,t in tests():
        q=pair(p,U,t)
        x,y=law(q,k),law(p,k)
        z=lib.marg(y,U)
        d=mn(z)-mn(x)
        print(name,' min(height/M) %.9g %.9g empty gap %.10g mean-gap %.9g product deficit %.4g'%(min(d),min(d@G(q)),z.get((0,)*len(q),0)-x.get((0,)*len(q),0),d.sum(),lib.dominated(product(p,k),y)))
    print('input', [lib.stab(np.zeros((1,1)),lib.B1(1,0),[h],hb=10) for h in (1,2)])
