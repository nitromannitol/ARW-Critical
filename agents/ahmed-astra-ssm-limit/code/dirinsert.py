from dirloss import *
def insert(P,i):
 n=len(P);X,p,A,B,_=op(P);N=len(p)
 C=(A[i]+B[i])[:,X[:,i]==0]/2
 I=np.delete(np.arange(n),i)
 Q=P[I][:,I]+P[I,i,None]*P[i,I]/(1-P[i,i])
 Z,v,Au,Bu,_=op(Q)
 assert np.max(abs(C@v-p))<1e-6
 c=C.T*np.sqrt(v[:,None]/p[None,:])
 a=A.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
 b=B.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
 V=(b-a).sum(0)
 E=(V+V.T)/2
 d=np.eye(N)-c.T@c
 L=(d@V+V.T@d)/2
 diag=np.linalg.inv(np.eye(n)-P).diagonal().max()
 g=sl.eigvalsh(L,d+1.e-9*np.eye(N),eigvals=(0,1))
 q=sl.eigvalsh(L-.5/diag*d,eigvals=(0,1))
 return [q[0],g[1]*diag,g[0]*diag,sl.eigvalsh(d)[1]]
if __name__=='__main__':
 for shape in [[n] for n in range(2,9)]+[[2,2],[2,3],[2,4],[2,2,2]]:
    P=.9957*kernel(shape)
    try:print(shape,np.round(np.min([insert(P,i) for i in range(len(P))],axis=0),7),flush=True)
    except ValueError:pass
 np.random.seed(34842)
 for kind in ['loop','bip','line','mixed']:
    val=np.array([1.,1.e3,1.,1.e3]);ps=[None]*4
    for i in range(300):
        n=np.random.randint(2,6)
        P=np.random.random((n,n))**4
        if kind=='bip':P*=np.indices(P.shape).sum(0)%2
        if kind=='line':P*=abs(np.arange(n)[:,None]-np.arange(n)[None,:])==1
        P=(P+P.T)
        if kind=='mixed':P*=1-np.eye(n)
        P=.991*P/P.sum(1).max()
        try:a=insert(P,np.random.randint(n))
        except ValueError:continue
        for j in np.flatnonzero(a<val):ps[j]=P
        val=np.minimum(val,a)
    print(kind,np.round(val,6),ps[0] if val[0]<-1.e-6 else 'ok',flush=True)
