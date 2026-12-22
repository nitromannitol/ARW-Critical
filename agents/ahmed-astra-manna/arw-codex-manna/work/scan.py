from fourier import *
rng=np.random.default_rng(990111)
def batch(n,b,step):
    r=rng.random
    W=r((b,n,n))**(1.+step%9)*(r((b,n,n))<.6)
    if step%4!=0:W*=1-np.eye(n)
    if step%5==2:W=W+W.transpose(0,2,1)
    W+=1e-5*r((b,n,n))
    s=W.sum(-1,keepdims=True)
    kill=10**rng.uniform(-3.5,-.01,(b,n,1))
    if step%3==1:kill=r((b,n,1))
    P=W/s*(1-kill)
    H=P*r((b,n,n))**rng.uniform(.01,4.,(b,1,1))
    if step%3==0:H=P.copy();H[:,0,:]*=r((b,1))
    if step%3==1:H=P.copy();H[:,0,1]*=r((b,))
    return H,P
def run(shape,num,bs,mix=False):
    n=len(shape);tot=0;worst=np.zeros(4);bad=0
    for step in range(num):
        H,P=batch(n,bs,step)
        lamb=2*rng.random((bs,n))-1 if mix else None
        if mix:lamb[:,0]=-1.
        try:
            A,B,m,pi=cov(P,shape,lamb)
            u=spectral(H,shape,lamb=lamb)
        except np.linalg.LinAlgError: continue
        G=np.linalg.inv(np.eye(n)-H)
        D=((m-u)[:,None,:]@G)[:,0,:];Z=pi[:,-1]-spectral(H,shape,True,lamb)[1][:,-1]
        ok=(np.min(pi,axis=1)>-1e-8)&(abs(pi.sum(-1)-1)<1e-8) & (np.max(np.linalg.inv(np.eye(n)-P),axis=(1,2))<100)
        tot+=ok.sum()
        for slot,M in enumerate([A,B,D,Z[:,None]]):
            M=M.copy()
            M[~ok]=0
            if np.min(M)<min(worst[slot],-1.e-8):
                idx=np.unravel_index(np.argmin(M),M.shape);i=idx[0]
                worst[slot]=M[idx]
                print(shape,mix,tot,'id',slot,idx[1:],M[idx],P[i].tolist(),H[i].tolist() if slot>=2 else '',lamb[i].tolist() if mix else '',flush=True)
                bad+=1
    print('total',tot,shape,mix,'min',worst,flush=True)
if __name__=='__main__':
    for dim,b,nt in [(3,750,120),(4,300,100),(5,100,80)]:
        for mix in [False,True]:run((2,)*dim,nt,b,mix)
    for shape in [(2,2,3),(3,3,3),(2,3,4),(3,4),(4,4,2),(2,3,2,2),(2,2,2,3)]:
        run(shape,100,120)
