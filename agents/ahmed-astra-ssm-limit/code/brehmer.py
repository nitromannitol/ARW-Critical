from dirloss import *
def screen(P):
 n=len(P);X,p,A,B,_=op(P);N=len(p)
 a=A.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
 b=B.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
 t=lambda M:M.transpose(0,2,1)
 c=(a+b)*.5
 h=b-a
 E=(h+t(h)).sum(0)/2
 diag=np.linalg.inv(np.eye(n)-P).diagonal().max()
 d=np.eye(N)-t(c)@c
 L=E-t(c)@E@c
 g=[sl.eigvalsh(l-.5/diag*u,eigvals=(0,1))[0] for l,u in zip(L,d)]
 def z(M):return min(sl.eigvalsh(l,eigvals=(0,1))[0] for l in M)
 R=[z(L),min(g)]
 for u in [a,c]:
    d=np.eye(N)-t(u)@u
    for v in [a,c]:
        R.append(min(z(w-t(v)@w@v) for w in d))
 return np.array(R)
if __name__=='__main__':
 for shape in [[n] for n in range(2,8)]+[[2,2],[2,3]]:
    try:print(shape,np.round(screen(.9949*kernel(shape)),6),flush=True)
    except ValueError:pass
 np.random.seed(34842)
 for kind in ['loop','bip','line','rev']:
    val=np.zeros(6);ps=[None]*6
    for i in range(500):
        n=np.random.randint(2,6)
        P=np.random.random((n,n))**5
        if kind=='bip':P*=np.indices(P.shape).sum(0)%2
        if kind=='line':P*=abs(np.arange(n)[:,None]-np.arange(n)[None,:])==1
        P=(P+P.T)
        if kind=='rev':
            p=P.sum(1)+np.random.random(n)**7
            P=.99*P/p[:,None]
            # transpose energy sum uses invariant weights
            continue
        else:P=.995*P/P.sum(1).max()
        try:a=screen(P)
        except ValueError:continue
        for j in np.flatnonzero(a<val):ps[j]=P
        val=np.minimum(val,a)
    print(kind,np.round(val,6),ps[0] if val[0]<-1.e-6 else ps[1],flush=True)
