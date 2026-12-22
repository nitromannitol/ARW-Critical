from projmark import *
def screen(P,tag):
    X,p,A,B,R=op(P)
    S,pp=Q(P);n=len(P)
    sign=1-2*X;k=1-P.sum(1)
    g0=np.linalg.inv(np.eye(n)[None,:,:]-sign[:,:,None]*P)
    val=(g0@(sign*k)[:,:,None])[:,:,0]
    fr=np.prod(np.where(X[None,:,:],val[:,None,:],1.),axis=-1)
    G=np.linalg.inv(np.eye(n)-P)
    for r in (sign,val):
        H1=0
        for i in range(n):
            pos=X[:,i]==1
            H1+=g0[:,i,:]*r*(fr[:,~pos]@p[pos])[:,None]
        H1[0]=0
        H=-np.linalg.solve(fr,H1)
        Y=S@H
        N=np.minimum(0,Y).sum(1)/G
        T=Y.sum(1)/G
        E=np.einsum('iqM,qr->iMr',Y,X@G)
        E-=np.einsum('iqM,ijq,jr->iMr',Y,B,X@G)
        E+=np.einsum('iM,ir->iMr',Y.sum(1),P@G)
        Sgn=np.min(E/(G[:,:,None]*G[:,None,:]))
        print(tag,('exit' if r is sign else 'sends'), 'min',np.round(N.min(),6),np.unravel_index(N.argmin(),N.shape),'total',np.round(T.min(),6),'pair',np.round(Sgn,6),flush=True)
if __name__=='__main__':
 for a in [.99913,.97,.75,.4,.1]:
  for box in [(n,)for n in range(2,10)]+[(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
    try:screen(a*kernel(box),(box,a))
    except ValueError:pass
