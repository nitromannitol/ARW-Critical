"""Separate reversible domain and reversible edge questions. Character interpolation for binary rules."""
from fourier import *
from revscan import paired
rng=np.random.default_rng(50712332)
def binary(P,par):
    n=P.shape[-1];I=np.eye(n);H=arrays((2,)*n)[0]
    a=par[:,0:1,:];d=par[:,1:2,:] # K01, K10
    eig=1.-(a+d)*H
    t=1.-eig
    q=np.linalg.solve(I-eig[...,None]*P[...,None,:,:],t[...,None])[...,0]
    v=(1.-(1.+d/a)*H)*(1.-(q@P.transpose(0,2,1)))
    F=np.prod(np.where(H,v[...,None,:],1.),axis=-1)
    F/=np.abs(F).max(2,keepdims=True)
    p=np.linalg.inv(F)[:,:,0]
    return p@H,p,F
def generate(n,b,s):
    r=rng.random
    a=10.**rng.uniform(-2.,0.,(b,2,n))
    if s%4==0:a[:,0]=1.
    if s%4==1:a[:,1]=1.
    if s%4==2:a=1.-a
    if s%5==0:a[:]=1.
    if s%7==1:a[:,0]=a[:,1]
    if s%3==2:
        a=np.repeat(a[:,:,:1],n,axis=-1)
    if s%5==3:a[:,1]=1.;a[:,0]=1.-r((b,n))**5
    return a
def scan(n,b,nt):
    num=0
    for s in range(nt):
        P=paired(n,b,s)
        a=generate(n,b,s)
        if s%7==3:
            P=P*(1.-.45*np.eye(n).sum(0)[None,:,None])+.45*np.eye(n)
        k=n-1-(s%3==1 and n>3)
        Q=P[:,:k,:k]
        try:
            m,p,F=binary(P,a);v,w,H=binary(Q,a[:,:,:k])
        except np.linalg.LinAlgError:continue
        g=np.linalg.inv(np.eye(k)-Q)
        d=((m[:,:k]-v)[:,None,:]@g)[:,0,:]
        good=(np.min(p,axis=1)>-1.e-9)&(np.min(w,axis=1)>-1.e-9)&(np.max(np.linalg.inv(np.eye(n)-P),axis=(1,2))<100)
        d[~good]=0;num+=good.sum()
        for i in np.where(d.min(1)<-1.e-9)[0]:
            if np.linalg.cond(F[i])>2.e5 or np.linalg.cond(H[i])>2.e5:continue
            print('hit',n,k,num,d[i],P[i].tolist(),a[i].tolist(),flush=True);return
    print('done',n,num,flush=True)
def edge():
    for n in range(3,8):
        for a in [1/12,1/8,.18,.23]:
            r=a/(1-a)
            Q=(1-a)*np.eye(n,k=-1)+a*np.eye(n,k=1)
            P=Q.copy();P[0,-1]=a*r**(n-1);P[-1,0]=a
            d=(spectral(P)-spectral(Q))@np.linalg.inv(np.eye(n)-Q)
            print('edge',n,a,d,flush=True)
if __name__=='__main__':
    edge()
    for n,b,N in [(3,1000,300),(4,400,640),(5,160,300),(6,70,180)]:scan(n,b,N)
