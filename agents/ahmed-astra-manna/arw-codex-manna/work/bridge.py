from revscan import paired
from fourier import *
from scan import batch
def trial(n,k,b,step,typ):
    if typ<2: P=batch(n,b,step)[1] if typ==0 else paired(n,b,step)
    else:
        z=(np.random.rand(b,n,n)**4)
        P=(z+z.swapaxes(1,2))*(1-np.eye(n))
        P=P/(P.sum(-1).max(1)[:,None,None]+.005) 
    P[:,:k,k:]=0;P[:,k:,:k]=0
    Q=P.copy()
    for i,j in [(k-1,k),(k,k-1)]:P[:,i,j]=(1-P[:,i].sum(-1))*(1-.98*np.random.rand(b)**(1+step%4))
    if typ==2:P[:,k-1,k]=P[:,k,k-1]=np.minimum(P[:,k-1,k],P[:,k,k-1])
    m,p,F,_,_=spectral(P,extra=True)
    x,u,G,_,_=spectral(Q,extra=True)
    t=(P[:,k-1,k]*P[:,k,k-1])
    valid=(p.min(1)>-1.e-8)&(u.min(1)>-1.e-8)&(t>1.e-6)
    bad=np.column_stack(((m-x).sum(1),(m[:,:k]-x[:,:k]).sum(1),(m[:,k:]-x[:,k:]).sum(1)))
    bad[~valid]=1.
    for l in range(3):
        i=np.argmin(bad[:,l])
        if bad[i,l]<-1.e-9 and np.linalg.cond(F[i])<1.e5 and np.linalg.cond(G[i])<1.e5:
            print('negative',n,k,typ,l,bad[i],P[i].tolist(),flush=True)
            return 1
    return 0
if __name__=='__main__':
    np.random.seed(1859)
    for n,k,b,nt in [(3,1,700,120),(4,2,300,70),(4,1,300,70),(5,2,80,50),(6,3,35,40)]:
        for typ in range(3):
            ct=0
            for step in range(nt):
                try:ct+=trial(n,k,b,step,typ)
                except np.linalg.LinAlgError:continue
                if ct>=3:break
            print('done',n,k,typ,ct,flush=True)
