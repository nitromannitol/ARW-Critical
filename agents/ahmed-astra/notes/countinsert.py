from finite import *
def prob(g):
    b=(np.arange(g.N)[:,None]>>np.arange(g.n))&1
    return np.bincount(b.sum(1), weights=g.pi)
def trans(a,b):
    l=np.cumsum(b)-np.cumsum(a[:-1])
    r=np.cumsum(a[::-1])[:-1][::-1]-np.r_[np.cumsum(b[:0:-1])[::-1],0.]
    return np.where(np.cumsum(b)<.5,l,r)/b
def collect(g):
    a=prob(g)
    ans=[]
    for i in range(g.n):
       b=prob(g.remove(i))
       d=trans(a,b)
       if b.min()<1e-7: continue
       cov=np.dot(d*b,np.arange(g.n)-np.arange(g.n)@b)
       ans.append([np.diff(d).max(),cov])
    return np.max(ans,axis=0) if ans else (-1.,-1.)
if __name__=='__main__':
    np.random.seed(251)
    coun=0
    for n in range(3,7):
      vals=[]
      for m in range(800):
        g=rand(n,np.exp(np.random.uniform(-2,2,None if m%3==0 else n)),m%2)
        v=collect(g)
        if max(v)>1e-6:
           coun+=1
           if coun<=3:print('n',n,'run',m,v,g.P,g.c,flush=True)
        vals.append(v)
      print(n,coun,np.max(vals,axis=0),flush=True)

