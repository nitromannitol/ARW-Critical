from pos import *
def moments(P,obs=None):
    n=len(P)
    H=np.array(list(itertools.product([0,1],repeat=n)))
    m=len(H);s=1-2*H
    R=np.linalg.inv(np.eye(n)-s[:,:,None]*P)*s[:,None,:]
    r=R@(1-P.sum(1))
    def mg(x):return np.prod(np.where(H[None,:,:],x[:,None,:],1.),axis=-1)
    F=mg(r)
    if np.linalg.cond(F)>2e6:raise ValueError('sing')
    L=np.linalg.inv(F)
    A=L@(r.T[:,:,None]*F)
    G=R[0]
    p=L[:,0]
    if p.min()<1.e-9:raise ValueError()
    O=np.zeros(n);O[obs if obs is not None else n-1]=1
    if isinstance(obs,np.ndarray): O=obs
    d=R@O
    derivs=np.array([mg(r+x*d) for x in [.24,-.24,.12,-.12]]) if False else None
    dF=np.zeros_like(F)
    ddF=np.zeros_like(F)
    U=np.ones_like(F)
    for j in range(n):
        f=np.where(H[None,:,j],r[:,j,None],1.)
        df=d[:,j,None]*H[None,:,j]
        ddF=ddF*f+dF*df
        dF=dF*f+U*df
        U=U*f
    D=L@(r.T[:,:,None]*dF+d.T[:,:,None]*F-dF@A)
    E=ddF[0][None,:]+d[0,:,None]*dF[0][None,:]-dF[0]@D-ddF[0]@A
    if E.min()<-1e-6:raise ValueError()
    ev=np.zeros((m,n))
    for i in range(n):
        ix=H[:,i]==1
        ev+=R[:,i,:]*(F[:,~ix]@p[ix])[:,None]
    ev[0]=0
    V0=L@ev
    V=A@V0-V0[None,:,:]+G[:,None,:]*p[None,:,None]
    if V.min()<-1e-6:raise ValueError()
    # serial M_ci Z_ao and M_ci phi(Z_ao) with all M observed at j, Z at o
    Q=D.sum(1)
    ds=V-G[:,None,:]*p[None,:,None]
    serial=np.einsum('cyj,ay->cja',ds,E)
    lin=np.einsum('cyj,ay->cja',ds,Q)
    if np.max(abs(Q@p-d[0]))>1.e-6:raise ValueError()
    return G,p,E@p,serial,lin
if __name__=='__main__':
 np.random.seed(931)
 for kerneltype in ('line','bip','sym','nohold','dir'):
    mx=np.zeros(4); data=[None]*4
    for t in range(2000):
        n=np.random.randint(3,7)
        b,c=np.indices((n,n))
        x=np.random.random((n,n))**5
        if kerneltype=='line':x*=abs(b-c)==1
        if kerneltype=='bip':x*=(b+c)%2
        if kerneltype=='nohold':x*=1-np.eye(n)
        if kerneltype in ('line','bip','sym'):
            x+=x.T.copy()
            x*=.991/x.sum(1).max()
        else:x*=.991/(x.sum(1)+np.random.random(n)**5)[:,None]
        o=np.random.randint(n)
        try:G,p,F,s,l=moments(x,o)
        except (ValueError,np.linalg.LinAlgError):continue
        i,j,a=np.indices(s.shape)
        scale=G[a,j]*G[i,o]
        z=(s/np.maximum(scale,1.e-7))
        for u,m in enumerate([i==i,(i!=o)&(j!=o), (i!=o)&(j!=o)&(a!=o)&(a!=i)&(a!=j), (i!=o)&(j!=o)&(a!=o)&(a!=i)&(a!=j)&(x[o].sum()<.05)]):
            k=np.unravel_index((z*m).argmax(),z.shape)
            if z[k]*m[k]>mx[u]:mx[u]=z[k];data[u]=(o,k,s[k],l[k],scale[k],x.tolist())
    print(kerneltype,mx,data[2],flush=True)
