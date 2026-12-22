from test import *
import itertools
def check(p):
    n=len(p)
    states=np.array(list(itertools.product([0,1],repeat=n)))
    s=1.-2*states
    a=np.eye(n)-s[:,:,None]*p
    g=np.linalg.inv(a)
    z=g@(s*(1-p.sum(1)))[:,:,None]
    z=z[:,:,0]
    c=np.prod(np.where(states[None,:,:],z[:,None,:],1),axis=2)
    out=np.linalg.inv(c)
    pr=out[:,0]
    if min(pr)<-1e-7 or abs(out).max()>1e4:return 0,0
    L=(states-.5)@g[0]
    v=pr@L
    deriv=np.array([np.where(states[:,i][None,:],np.prod(np.where(np.delete(states,i,axis=1)[None,:,:],np.delete(z,i,axis=1)[:,None,:],1),axis=2),0.)@pr for i in range(n)]).T
    loss=np.einsum('ab,abc->ac',deriv,g)*s
    d=np.einsum('ak,ai,aj->ijk',out.T@L,loss,1-z)
    den=np.einsum('i,jk->ijk',v,g[0])
    r=(d+den)/(g[0].max()+den)
    return r.min(),(np.unravel_index(r.argmin(),r.shape),v,d+den)
if __name__=='__main__':
    rng=np.random.default_rng(1203)
    w=-1e-9
    for z in range(25000):
        n=3+z%2
        p=rng.dirichlet(np.ones(n+1)*.22,n)[:,:n]
        p=p*(1-np.eye(n))
        if z%3==0:p[np.where(rng.random((n,n))<.35)]=0.
        try:r,details=check(p)
        except np.linalg.LinAlgError:continue
        if r<w:
            print(z,r,p,details);w=r
    print('done',w)
