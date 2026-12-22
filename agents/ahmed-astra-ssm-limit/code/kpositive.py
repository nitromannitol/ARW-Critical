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
       H1+=g0[:,i,:]*sign*(fr[:,~pos]@p[pos])[:,None]
    H1[0]=0
    H=-np.linalg.solve(fr,H1)
    V=1+(H-A@H)/p[None,:,None]/G[:,None,:]
    if U.min()<-1.e-6 or V.min()<-1.e-5:return
    C=np.einsum("isj,hsx,s->ijhx",V,U,p,optimize=True)
    if np.min(G)<1.e-10:return
    w=G[0]/G[:,0]
    D=((1-C).transpose(2,3,0,1)*G)/w[None,:]
    D=(D+D.transpose(0,1,3,2))*.5
    q=np.diagonal(D,axis1=2,axis2=3)
    v=np.maximum(q,1.e-10)
    R=D/np.sqrt(v[:,:,:,None]*v[:,:,None,:])
    E=np.linalg.eigvalsh(R)
    B=(D+np.sqrt(v[:,:,:,None]*v[:,:,None,:]))
    A=np.einsum('hxij,i,j->hx',D,(w*(1-P.sum(1))),w*(1-P.sum(1)))
    return [(t.min(),np.unravel_index(t.argmin(),t.shape)) for t in (E,B,A)]
if __name__=='__main__':
    from sym import sym
    np.random.seed(87)
    for a in [.99719,.92,.7]:
        for box in [(n,)for n in range(2,10)]+[(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
            try:print(a,box,test(a*kernel(box),''),flush=True)
            except ValueError:pass
    for H in ['path','random','sym']:
        w=[(0,None)]*3
        for z in range(4000):
            n=np.random.randint(3,7)
            if H=='path':
                P=sym(n,scale=3,loop=0.,path=True)
            elif H=='sym':
                P=sym(n,scale=3,loop=.4,path=False)
            else:
                P=np.random.random((n,n))**3
                if H=='random':P+=P.T
                P=P/(P.sum(1)[:,None]+np.random.random((n,1))**5)
            P=P*.997
            try:L=test(P,'')
            except (ValueError,np.linalg.LinAlgError):continue
            if L is None:continue
            for j,(t,q) in enumerate(L):
                if t<w[j][0]:w[j]=(t,(q,P.copy()))
            if max(z[0]for z in w)<-1.e-4:break
        print(H,z,[(round(v,8),q[0] if q else None)for v,q in w],flush=True)
        for v,q in w:
            if v<-1.e-5:print(q[1].tolist(),flush=True)
