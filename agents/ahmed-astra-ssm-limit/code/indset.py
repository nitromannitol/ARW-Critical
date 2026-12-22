from share import *
def bad(L):
    n=len(L)
    E=isgood(L,L*0)
    if not E[0]:return
    H=np.arange(len(E))[E]
    ex=E[H[:,None]|(2**np.arange(n))] & ((H[:,None] & (2**np.arange(n)))==0)
    M=H[np.sum(ex,axis=1)==0]
    if len(set(bin(m).count("1") for m in M))>=2:return list(M),0
    count=np.array([bin(k).count("1") for k in H])
    I,J=np.where(count[:,None]<count[None,:])
    Msk=np.sum(ex * (2**np.arange(n)),axis=1)
    b=np.flatnonzero((Msk[I]&H[J])==0)
    if len(b):
        k=b[0];return M.tolist(),(int(H[I[k]]),int(H[J[k]]))
if __name__=='__main__':
  np.random.seed(873)
  for m in (1,2,3,10,30):
    for n in (3,4,5,6,8):
      for k in range(5000):
        L,_,_=random(n,m,True)
        b=bad(L)
        if b:
            print('fail',m,n,k,b,np.diff(L,axis=1).tolist(),flush=True);break
      else:
        print('pass',m,n,flush=True);continue
      break
