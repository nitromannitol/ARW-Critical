from pos import *
from sym import sym
def check(P):
    n=len(P);X,p,A,B,R=op(P)
    if min(p)<1e-10:raise ValueError("pi")
    G=np.linalg.inv(np.eye(n)-P)
    F=X@G
    U=(G[:,None,:]+F-A.transpose(0,2,1)@F)
    sign=1-2*X;k=1-P.sum(1)
    g0=np.linalg.inv(np.eye(n)[None,:,:]-sign[:,:,None]*P)
    val=(g0@(sign*k)[:,:,None])[:,:,0]
    fr=np.prod(np.where(X[None,:,:],val[:,None,:],1.),axis=-1)
    if np.linalg.cond(fr)>8e5:raise ValueError("cond")
    H1=0
    for i in range(n):
       pos=X[:,i]==1
       H1+=g0[:,i,:]*sign*(fr[:,~pos]@p[pos])[:,None]
    H1[0]=0
    H=-np.linalg.solve(fr,H1)
    v=G[:,None,:]*p[None,:,None]+(H-A@H)
    if U.min()<-1e-6 or v.min()<-1e-6:raise ValueError("min")
    Z=np.einsum('hqj,iqh->hij',v,U)
    den=G[:,None,:]*G.T[:,:,None]
    rate=np.where(den>1e-8,Z/(den+1e-20),0)
    idx=np.indices(rate.shape)
    met={}
    for k,cond in zip(['same','adj','far'],[idx[1]==idx[2],(P>0)[None,:,:],True]):
        masked=np.where(cond & (idx[0]!=idx[1])&(idx[0]!=idx[2]),rate,-1.)
        arg=np.unravel_index(masked.argmax(),rate.shape)
        met[k]=(masked[arg],arg,den[arg])
    return met
if __name__=='__main__':
 np.random.seed(38142)
 for shape in [[n] for n in range(2,10)]+[[2,3],[2,4],[3,3],[2,2,2]]:
    for a in [.45,.995,1.]:
      try: z=check(a*kernel(shape))
      except ValueError: continue
      print(shape,a,*[round(x[0],5) for x in z.values()],flush=True)
 for kind in ['loop','dir','sym','path','sparse']:
    best={}
    for it in range(5000):
        n=np.random.randint(3,7)
        P=np.random.random((n,n))**4
        if kind=='path':
            P*=np.abs(np.indices(P.shape)[0]-np.indices(P.shape)[1])==1
        if kind!='loop':np.fill_diagonal(P,0)
        if kind=='sparse':
            P*=(np.random.random(P.shape)<.25)
        if kind=='dir':
            P/=P.sum(1)[:,None]+np.random.random((n,1))**2+.005
        else:
            P=P+P.T
            P*=np.random.uniform(.25,.999)/(P.sum(1).max()+.0001)
        try: z=check(P)
        except ValueError: continue
        for k,v in z.items():
            if v[0]>best.get(k,([0],))[0][0]:
                best[k]=v,P.tolist()
    for k,v in best.items():
        print(kind,k,v[0],v[1] if v[0][0]>1.001 else '',flush=True)
