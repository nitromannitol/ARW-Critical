"""Look for reversible domain drops and measure size. Recheck candidates with the sampler."""
from fourier import *
rng=np.random.default_rng(9678)
def paired(n,b,step):
    r=rng.random
    W=r((b,n,n))**(1.+step%12)*(r((b,n,n))<.75)
    W*=1-np.eye(n)
    if step%3==1: W*= (np.eye(n,k=1)+np.eye(n,k=n-1))
    if step%3==2: W*= np.eye(n,k=1)
    W+=1e-8*r((b,n,n))*(1-np.eye(n))
    W=W+W.transpose(0,2,1)
    s=W.sum(-1,keepdims=True)
    kill=r((b,n,1))**(1+step%5)
    if step%5==1: kill*= (r((b,n,1))<.5)
    if step%5==3: kill=1-kill
    return W/s*(1-np.clip(kill,1e-4,.9999))
def scan(shape,b,nt):
    n=len(shape); mi=np.zeros(3);tot=0
    for step in range(nt):
        P=paired(n,b,step);Q=P[:,:-1,:-1]
        try:
            m,pi,F,_,_=spectral(P,shape,True)
            u,pj,Fj,_,_=spectral(Q,shape[:-1],True)
        except np.linalg.LinAlgError:continue
        G=np.linalg.inv(np.eye(n-1)-Q)
        d=m[:,:-1]-u
        D=(d[:,None,:]@G)[:,0,:]
        M=np.column_stack((D.min(1),d.sum(1),pj[:,0]-pi[:,:shape[-1]].sum(1)))
        good=(np.min(pi,axis=1)>-1.e-9)&(np.max(np.linalg.inv(np.eye(n)-P),axis=(1,2))<80)
        M[~good]=0;tot+=good.sum()
        for slot in range(3):
            if M[:,slot].min()<min(mi[slot],-1.e-9):
                for i in M[:,slot].argsort()[:8]:
                    if M[i,slot]>=min(mi[slot],-1.e-9):break
                    if np.linalg.cond(F[i])>1.e6 or np.linalg.cond(Fj[i])>1.e6:continue
                    mi[slot]=M[i,slot]
                    print('hit',slot,shape,tot,M[i],P[i].tolist(),flush=True);break
    print('DONE',shape,tot,mi,flush=True)
if __name__=='__main__':
    for shape,b,nt in [((2,)*4,600,350),((2,)*5,200,180),((3,3,3),300,100),((3,)*4,60,90),((2,3,2,3),90,120),((2,2,3,2),160,200)]:
        scan(shape,b,nt)
