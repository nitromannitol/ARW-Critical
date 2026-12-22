"""Screen the infinitesimal effect of a reversible one-vertex attachment.
Test bivariate nonnegative directions of the symmetric part."""
from fourier import *
from revscan import paired
def signs(n,b,nt):
    best=0;neg=0
    for s in range(nt):
        P=paired(n,b,s)
        try:
            A,_,m,pi=cov(P)
        except np.linalg.LinAlgError:continue
        # d_i=P_0i/P_i0 
        d=np.ones((b,n));d[:,1:]=P[:,0,1:]/P[:,1:,0]
        M=A*d[:,None,:,None]
        M=.5*(M+M.swapaxes(1,2))
        H=M.diagonal(axis1=1,axis2=2).swapaxes(1,2)
        ok=(np.min(pi,axis=1)>-1.e-9)&(np.min(H,axis=(1,2))>0)&(np.max(np.linalg.inv(np.eye(n)-P),axis=(1,2))<50)
        g=np.maximum(1.e-24,H)
        r=M/np.sqrt(g[:,:,None,:]*g[:,None,:,:])
        r[~ok]=0
        for k in range(4):
            i,l,j,w=np.unravel_index(r.argmin(),r.shape)
            if r[i,l,j,w]>=best:break
            if np.linalg.cond(spectral(P[i],extra=True)[2])<3.e4:
                best=r[i,l,j,w];print('min',n,s,best,l,j,w,H[i,:,w].tolist(),P[i].tolist(),flush=True)
                break
            r[i]=0
        if best<-1.01:break
    print('finished',n,best,flush=True)
if __name__=='__main__':
    for n,b,nt in [(3,700,100),(4,300,200),(5,120,100),(6,50,100)]:signs(n,b,nt)
