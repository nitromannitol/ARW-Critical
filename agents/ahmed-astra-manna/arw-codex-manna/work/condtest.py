from revscan import paired
from fourier import *
from scan import batch
def signs(P):
    m,p,F,q,H=spectral(P,extra=True)
    n=P.shape[-1]
    I=np.eye(n);e=1-2.*H
    z=1-q
    g=np.linalg.inv(I-e[...,None]*P[:,None,:,:])*e[...,None,:]
    grad=[]
    for i in range(n):
        J=H.copy();J[:,i]=0.
        a=np.prod(np.where(J,z[...,None,:],1.),axis=-1)
        grad.append((a*H[:,i]@p[...,None])[...,0])
    L=(np.stack(grad,axis=-1)[...,None,:]@g)[...,0,:]
    # derivative of full distribution
    inv=np.linalg.inv(F)
    D=(inv[:,None,:,:]@(L.swapaxes(1,2)[:,:,:,None]*q[:,None,:,:])).swapaxes(-2,-1)
    return D,p,F,H
def scan(n,b,nt):
    for kind in [0,1]:
        best=np.zeros(n-1)
        for s in range(nt):
            P=paired(n,b,s) if kind else batch(n,b,s)[1]
            try:
                g=np.linalg.inv(np.eye(n)-P)
                D,p,F,H=signs(P)
            except np.linalg.LinAlgError:continue
            for m in range(1,n):
                r=g.copy()
                r[:,m:,m:]-=np.linalg.inv(np.eye(n-m)-P[:,m:,m:])
                r=r.swapaxes(-1,-2)
                d=(D.reshape(b,n,n,2**m,-1).sum(-1)/np.maximum(p.reshape(b,2**m,-1).sum(-1)[:,None,None,:],1.e-8)).max(-1)
                t=np.where(r>1.e-7,d/np.maximum(r,1.e-16),0.)
                t[g.max((1,2))>20]=0
                for _ in range(3):
                    z=np.unravel_index(t.argmax(),t.shape)
                    if t[z]<=best[m-1]:break
                    i=z[0]
                    if np.linalg.cond(F[i])<2.e4:
                        best[m-1]=t[z];print(n,kind,m,s,t[z],z[1:],d[z],P[i].tolist(),flush=True);break
                    t[i]=0
        print('DONE',kind,n,best,flush=True)
if __name__=='__main__':
    for n,b,nt in [(3,500,40),(4,280,80),(5,100,80)]:scan(n,b,nt)
