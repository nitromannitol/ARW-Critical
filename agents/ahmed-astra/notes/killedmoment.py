from finite import *
def subdrive(g,i,u=None):
 p=g.P.copy()
 p[:,i]=0
 return Graph(p,g.c,g.exit)
def check(g,i,all_edges=True):
 a=subdrive(g,i)
 n=g.n
 Z=np.arange(g.N);N=(Z[:,None]>>np.arange(g.n)&1).sum(1)
 tests= (Z[:,None]&Z[None,:]==Z[None,:])*1.
 mea=g.pi@tests
 inv=np.linalg.inv(np.eye(g.n)-a.P)
 best=(-float('inf'),)
 edge=[]
 for j in range(n):
   if j==i:continue
   if all_edges:
    for k in range(n):
     if k==i or a.P[j,k]==0:continue
     edge.append((j,k))
   if g.exit[j]>0:edge.append((j,-1))
 for j,k in edge:
    z=1e-5
    plus=Graph(a.P,a.c,a.exit.copy())
    minus=Graph(a.P,a.c,a.exit.copy())
    if k==-1:plus.exit[j]+=z;minus.exit[j]-=z
    else:plus.P[j,k]+=z;minus.P[j,k]-=z
    for x in range(n):
        if x==i:continue
        p=inv[x,j]
        if p<1e-5:continue
        v=(plus.apply(g.pi,x)-minus.apply(g.pi,x))/(2*z*p)
        f=(v-g.pi)@tests
        arg=f.argmax()
        if best[0]<f[arg]:best=(f[arg],i,j,k,x,arg)
 return best
if __name__=='__main__':
 np.random.seed(722)
 for n in range(2,7):
  for g in [line(n)]+[rand(n,np.exp(np.random.uniform(-1,1,n)),k%2) for k in range(125)]:
    ans=check(g,0)
    if ans[0]>1e-6:print("fail",ans,g.P,g.c);exit()
  print(n,'passed',flush=True)
