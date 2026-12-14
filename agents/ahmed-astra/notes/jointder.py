from finite import *
def sigma(g,B=None):
  bits=np.arange(g.N)[:,None]>>np.arange(g.n)&1
  if B is None:B=range(g.n)
  v=np.zeros(g.N)
  for j in B:
    p=g.pi*bits[:,j]
    p0=np.zeros(g.N);p0[masks(g.n,j)]=p[masks(g.n,j,1)]
    v+=p-(p-g.apply(p0,np.r_[g.P[j],g.exit[j]]))*g.c[j]/(1+g.c[j])
  return v
def check(g):
 v=sigma(g)
 a=g.qs(v);i=a.argmin()
 return a[i],i//(g.N//2),i%(g.N//2)
if __name__=="__main__":
 for n in range(2,9):
    print("line",n,[check(line(n,c)) for c in (.1,1,3,10)],flush=True)
 np.random.seed(123)
 for n in range(2,7):
   for k in range(200):
    g=rand(n,np.exp(np.random.uniform(-2,2,n)),k%2)
    t=check(g)
    if t[0]<-1e-7:
      print(n,k,t,g.P,g.c,flush=True)
      break
   else:print('passed',n,flush=True)

