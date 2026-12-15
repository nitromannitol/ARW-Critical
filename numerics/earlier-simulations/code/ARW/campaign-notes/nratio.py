from finite import *
def columns(g,i):
    u=g.c[i]/(1+g.c[i])
    N=np.array([m.bit_count() for m in range(g.N)])
    x=fold(g.pi,i,0)
    t=g.q(-N*g.pi,i)
    n=masks(g.n,i);b=np.r_[g.P[i],g.exit[i]]
    ell=N[n]+1-np.array([g.apply(c,b)@N for c in np.eye(g.N)[n]])
    k=g.remove(i,'kill')
    k=Graph(k.P,k.c,np.delete(g.exit,i))
    return k,x,t,ell
def test(g,i=0,depth=4):
    k,x,t,e=columns(g,i)
    n=np.arange(k.N)
    if (x<0).any():return
    v=(t-x)@e
    worst=v,()
    for d in range(1,depth+1):
      for h in it.combinations_with_replacement(range(k.n),d):
        z=t-x
        for j in h:z=k.apply(z,int(j))
        if z@e>worst[0]:worst=z@e,h
    return v,worst
if __name__=='__main__':
 for n in range(2,8):
  g=line(n)
  for i in range((n+1)//2):
    print(n,i,test(g,i),flush=True)
 np.random.seed(799)
 for n in range(2,7):
    best=-10.,()
    for m in range(500):
       g=rand(n,np.exp(np.random.uniform(-1,1,None if m%3==0 else n)),m%2)
       res=test(g,0,3)
       if res[1][0]>best[0]:
          best=res[1][0],(g.P,g.c,res)
    print(n,best,flush=True)

