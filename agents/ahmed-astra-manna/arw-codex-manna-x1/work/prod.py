from test import *
import itertools
from engine_mixed import MixedNet
def chk(p,ks):
    R=MixedNet(p,ks)
    Y=R.pi()
    D=R.heights().astype(int)
    u=np.prod(np.array([m[D[:,j]] for j,m in enumerate(R.mus)]),axis=0)
    c=Y.reshape([R.B+1]*len(p))
    ret=[]
    for i in range(len(p)):
        a=np.moveaxis(c,i,0).reshape(R.B+1,-1)
        ret.extend((a.sum(axis=0)[None,:]*R.mus[i].cumsum()[:,None]-a.cumsum(axis=0)).flatten())
    return min(ret),lib.dominated(dict(zip(R.stable,u)),dict(zip(R.stable,Y)))
if __name__=='__main__':
    rng=np.random.default_rng(13)
    worst=-1.e-10
    for step in range(2000):
        ks=[rule('chain',K=np.array([list(rng.dirichlet([.2]*(min(i+2,3))))+[0]*max(1-i,0) for i in range(3)])) for _ in range(2)]
        if min(min(k[2]) for k in ks)<1e-7:continue
        p=np.array([[0.,1.],[1.,0.]])*rng.uniform(.1,1,(2,1))
        err,d=chk(p,ks)
        if err<worst or d>1e-10:
            print(step,p,ks,err,d);worst=err
        if d>1e-10: break
