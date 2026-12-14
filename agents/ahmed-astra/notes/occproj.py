from lower_check import *
def run(g,i,d=4,ntrials=100):
 T=g.remove(i);p=fold(g.pi,i,1)
 n=T.n
 mm=np.array([M(T,j) for j in range(n)])
 qq=(1-mm.sum(-1)).T
 best=(1,None)
 Y=p[None,:]
 for k in range(d):
    m=Y@qq
    if abs(m.min())>1e-10 and m.min()<best[0]:
        x,j=np.unravel_index(m.argmin(),m.shape)
        best=m.min(),np.unravel_index(x,(n,)*k)[::-1]+(j,)
    Y=(Y@mm).reshape(-1,T.N)
 for k in range(ntrials):
    seq=np.random.randint(n,size=3*d)
    t=p
    for z in seq:t=t@mm[z]
    if (t@qq).min()<best[0]:best=(t@qq).min(),list(seq)+[(t@qq).argmin()]
 return best
if __name__=="__main__":
 for n in range(3,8):
    g=line(n)
    print(n,[run(g,i,5) for i in range((n+1)//2)],flush=True)
 np.random.seed(27)
 for n in range(3,6):
    for m in range(250):
       g=rand(n,np.exp(np.random.uniform(-1,1,None if m%3==0 else n)),m%2)
       res=run(g,0)
       if res[0]<-1e-6:
          print(n,m,res,g.P,g.c,flush=True)
          break

