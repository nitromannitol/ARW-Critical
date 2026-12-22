"""Screen the optional stronger conjecture for adding x, using only h marks in U."""
from fourier import *
from scan import batch
from revscan import paired
def search(shape,bs,tot):
    n=len(shape);s=0
    for k in range(tot):
        P=batch(n,bs,k)[1] if k%2==0 else paired(n,bs,k)
        Q=P[:,:-1,:-1]
        try:
            m,p,F,_,_=spectral(P,shape,True)
            u,q,H,_,ht=spectral(Q,shape[:-1],True)
        except np.linalg.LinAlgError: continue
        h=np.linalg.solve(np.eye(n-1)-Q,P[:,:-1,-1:])[:,:,0]
        deltas=p.reshape(bs,-1,shape[-1]).sum(-1)-q
        e=np.ones((bs,len(ht),1))
        for j,v in enumerate(shape[:-1]):
            for i in range(v-1):
                a=(h[:,j:j+1]*(ht[:,j]>i))[:,:,None]
                r=np.zeros(e.shape[:-1]+(e.shape[-1]+1,))
                r[:,:,:-1]+=e*(1-a);r[:,:,1:]+=e*a;e=r
        d=((deltas[:,None,:]@e)[:,0,1:])[:,::-1].cumsum(1)
        d=np.column_stack([d.sum(1),d])
        good=(np.min(p,axis=1)>-1.e-9)&(np.max(np.linalg.inv(np.eye(n)-P),axis=(1,2))<60)
        d[~good]=0;s+=np.sum(good)
        for i in np.where(d.min(1)<-1.e-9)[0]:
            if np.linalg.cond(F[i])>1.e6 or np.linalg.cond(H[i])>1.e6:continue
            print(shape,k,P[i].tolist(),d[i],flush=True)
            if d[i,0]<-1.e-8:return
    print('done',shape,s,flush=True)
if __name__=='__main__':
 for sh,b,nt in [((2,2,2),800,150),((2,2,2,2),350,120),((2,2,2,2,2),120,80),((3,3,3),150,60),((2,2,3),400,100),((2,3,2,2),140,60)]:search(sh,b,nt)
