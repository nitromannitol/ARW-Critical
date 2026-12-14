from finite import *
def dif(g):
  bits=np.arange(g.N)[:,None]>>np.arange(g.n)&1
  n=bits.sum(1)
  m=[]
  for i in range(g.n):
    t=g.pi*bits[:,i]
    drop=np.zeros_like(t)
    drop[masks(g.n,i,0)]=t[masks(g.n,i,1)]
    forced=g.apply(drop,np.r_[g.P[i],g.exit[i]])
    m.append((t-forced)*(g.c[i]/(1+g.c[i]))/g.pi-bits[:,i])
  m=np.array(m)
  M=np.stack([m[:,masks(g.n,k,1)]-m[:,masks(g.n,k,0)] for k in range(g.n)])
  return M
if __name__=='__main__':
 np.random.seed(81)
 for n in range(2,8):
   for hom in [True,False]:
    a=1000;b=1000
    for k in range(100):
       G=rand(n,np.exp(np.random.uniform(-1,1,None if hom else n)),k%2)
       M=dif(G)
       a=min(a,M.min());b=min(b,M.sum(axis=1).min())
       if b<-1e-8:
          print(G.P,G.c)
          break
    print(n,hom,a,b,flush=True)

