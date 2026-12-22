from pos import *
def test(P,lab):
    n=len(P);X,p,A,B,R=op(P)
    if min(p)<1e-10:return
    G=np.linalg.inv(np.eye(n)-P)
    F=X@G
    U=(G[:,None,:]+F-A.transpose(0,2,1)@F)/G[:,None,:]
    sign=1-2*X;k=1-P.sum(1)
    g0=np.linalg.inv(np.eye(n)[None,:,:]-sign[:,:,None]*P)
    val=(g0@(sign*k)[:,:,None])[:,:,0]
    fr=np.prod(np.where(X[None,:,:],val[:,None,:],1.),axis=-1)
    if np.linalg.cond(fr)>1e6:return
    H1=0
    for i in range(n):
       pos=X[:,i]==1
       H1+=g0[:,i,:]*val*(fr[:,~pos]@p[pos])[:,None]
    H1[0]=0
    H=-np.linalg.solve(fr,H1)
    V=1+(H-A@H)/p[None,:,None]/G[:,None,:]
    if U.min()<-1.e-6 or V.min()<-1.e-5:return
    def stat(T):
       return np.linalg.norm(np.sqrt(p[None,:,None])*T,axis=1)**2
    i=n-1
    print(lab,'U',np.round(stat(U)[0,:],4),'V',np.round(stat(V)[0,:],4),'cross',np.round((U[0,:,i]*V[i,:,0])@p,4),flush=True)
    print('max',lab,round(stat(U).max(),4),round(stat(V).max(),4), np.max(abs(V.sum(1))),flush=True)
if __name__=='__main__':
    for a in [.99913,.97,.75,.4]:
      for box in [(n,)for n in range(2,10)]+[(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
        try:test(a*kernel(box),(box,a))
        except ValueError: pass
