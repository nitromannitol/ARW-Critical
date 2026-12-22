from gradmulti import *
def run(params):
    P=params
    n=len(P); A=np.arange(n)
    D,B,G=mat(P,A)
    p=stationary(P)@(1-seq(n))
    ref=G.T[:,:,None]*G[:,None,:]/np.diag(G)[:,None,None]
    L=np.maximum(D/p[:,None,None],-D/(1-p)[:,None,None])/np.maximum(ref,1.e-7)
    l=np.arange(n)
    cases=[np.diagonal(L,axis1=1,axis2=2), np.einsum('aji,ji->ai',D,np.eye(n))] 
    sx=np.arange(n)
    i=np.arange(n)
    L[sx,sx,:]=0;L[sx,:,sx]=0
    delta=np.einsum('ij,aji->ai',P,D)
    refav=np.einsum('ij,aji->ai',P,ref)
    m=np.maximum(delta/p[:,None],-delta/(1-p)[:,None])/np.maximum(refav,1.e-7)
    np.fill_diagonal(m,0)
    return L.max(), np.diagonal(L,axis1=1,axis2=2).max(),m.max()
if __name__=='__main__':
 np.random.seed(44)
 for kind in ['directed','reversible','symmetric']:
  for n in [3,4,5]:
   b=np.zeros(3)
   for t in range(7000):
    P=ex(kind,n-1)
    if kind=='symmetric':P=sym(n,np.random.uniform(.5,4),0,bool(t%2))
    try:r=np.array(run(P))
    except Exception:continue
    if r[1]>1.001 and b[1]<1:print('possible',kind,n,r,P.tolist(),flush=True)
    b=np.maximum(b,r)
   print(kind,n,b,flush=True)
