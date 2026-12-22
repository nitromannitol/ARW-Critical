from sym import *
from markgrad import *
def trial(P,symmetric=False):
    n=len(P)
    A=np.arange(n)
    D,B,G=mat(P,A)
    p=stationary(P)@(1-seq(n))
    ref=G.T[:,:,None]*G[:,None,:]/np.diag(G)[:,None,None]
    if symmetric:D=(D+D.transpose(0,2,1))/2.
    ratio=np.maximum(D/p[:,None,None],-D/(1-p)[:,None,None])/np.maximum(1.e-9,ref)
    if symmetric:
        ratio=ratio*(P>0)[None,:,:]
    x,j,i=np.unravel_index(np.argmax(ratio),ratio.shape)
    return ratio[x,j,i],x,i,j,p[x],D[x,j,i],ref[x,j,i]
def valid(P,R,symmetric):
    value,x,i,j,p,dd,ref=R
    h=min(1e-6,.5*(1-max(P[i].sum(),P[j].sum())))
    if h<1e-11 or ref*h<1e-10:return False
    q=sorted_stat(P)@(1-seq(len(P)))
    T=P.copy()
    T[i,j]+=h
    if symmetric:T[j,i]+=h
    v=sorted_stat(T)@(1-seq(len(P)))
    d=(v[x]-q[x])/h/(1.+symmetric)
    return abs(d-dd)<.01*abs(dd)
if __name__=='__main__':
 np.random.seed(233)
 for symmetric in [False,True]:
    for kind in ['path','bip','mixed','loop','grid']:
      for n in [3,4,5,6]:
        best=0
        for j in range({3:2000,4:5000,5:2000,6:500}[n]):
            P=sym(n,np.random.uniform(.5,4),.995*(kind=='loop'),kind=='path')
            if kind=='bip':
                mask=np.arange(n)%2
                P=P*(mask[None,:]!=mask[:,None])
                P=P/P.sum(axis=1).max()*.995
            if kind=='grid':P=kernel([n])*np.random.uniform(.4,.999)
            try:R=trial(P,symmetric)
            except Exception:continue
            if R[0]>best:
                if R[0]>1.0005:
                    try:
                        if not valid(P,R,symmetric):continue
                    except Exception:continue
                    print('failure',symmetric,kind,n,R,P.tolist(),flush=True)
                    best=R[0];break
                best=R[0]
        print('done',symmetric,kind,n,best,flush=True)
