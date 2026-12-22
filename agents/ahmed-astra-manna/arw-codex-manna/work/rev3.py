"""Screen reversible domain extensions with non-cyclic 3-state site chains."""
from rev2 import *
def panels(shape,K):
    b,n=K.shape[:2]
    H=arrays(shape)[0]
    v=[];t=[]
    for j,r in enumerate(shape):
        M=K[:,j,:r,:r]
        z,U=np.linalg.eig(M)
        ind=np.argsort(abs(z-1),axis=1)
        z=np.take_along_axis(z,ind,axis=-1)
        U=np.take_along_axis(U,ind[:,None,:],axis=-1)
        U=U/U[:,:1,:]
        U[:,:,0]=1.;z[:,0]=1.
        v.append(U.swapaxes(1,2));t.append(z[:,H[:,j]])
    return H,np.stack(t,axis=-1),v
def anyrule(P,shape,K):
    n=len(shape);I=np.eye(n)
    H,eig,v=panels(shape,K)
    q=np.linalg.solve(I-eig[...,None]*P[...,None,:,:],(1-eig)[...,None])[...,0]
    factor=1.-q@P.transpose(0,2,1)
    F=1.
    for j in range(n):
        f=v[j][:,H[:,j],:]*(factor[:,:,j,None]**np.arange(shape[j]))
        F=F*f[:,:,H[:,j]]
    F/=np.abs(F).max(2,keepdims=True)
    p=np.linalg.inv(F)[:,:,0]
    return p.real@H,p.real,F
def randk(shape,b,s):
    k=len(shape)
    K=np.zeros((b,k,3,3))
    for j,h in enumerate(shape):
        for i in range(h):
            t=min(h,i+2)
            v=rng.random((b,t))**(s%8+1)+.001
            if s%6==1 and i<t-1:v[:,i+1]+=1.
            if s%6==2 and i<t-1:v[:,i+1]=200.
            if s%6==4:v[:,(i+1)%h]+=2.
            if h==2: v[:,(i+1)%h]+=100.
            K[:,j,i,:t]=v/v.sum(-1,keepdims=True)
        if s%3==0 and j>0 and h==shape[j-1]:K[:,j]=K[:,j-1]
    return K
def scan3(shape,b,nt):
    num=0;n=len(shape)
    for s in range(nt):
        P=paired(n,b,s)
        a=randk(shape,b,s)
        k=n-1
        Q=P[:,:k,:k]
        try:
            m,p,F=anyrule(P,shape,a);v,w,H=anyrule(Q,shape[:k],a[:,:k])
        except np.linalg.LinAlgError:continue
        g=np.linalg.inv(np.eye(k)-Q)
        d=((m[:,:k]-v)[:,None,:]@g)[:,0,:]
        good=(np.min(p,axis=1)>-1.e-9)&(np.min(w,axis=1)>-1.e-9)&(np.max(np.linalg.inv(np.eye(n)-P),axis=(1,2))<100)
        d[~good]=0;num+=good.sum()
        for i in np.where(d.min(1)<-1.e-9)[0]:
            if np.linalg.cond(F[i])>2.e5 or np.linalg.cond(H[i])>2.e5:continue
            print('hit',n,k,num,d[i],P[i].tolist(),a[i].tolist(),flush=True);return
    print('done',shape,num,flush=True)
if __name__=='__main__':
    for shape,b,N in [((3,3,3),350,300),((3,3,2),300,140),((3,2,3,2),150,210),((3,3,3,3),40,220),((2,2,2,3),330,120)]:scan3(shape,b,N)
