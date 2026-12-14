from nratio import *
def elem(g,i=0):
  k,x,t,e=columns(g,i)
  vals=[]
  for j in range(k.n):
    inds=masks(k.n,j)
    p=np.r_[k.P[j],k.exit[j]]
    bmat=np.array([k.apply(v,p) for v in np.eye(k.N)[inds]])
    diff=e[inds|1<<j]-bmat@e
    vals.append((diff.min(),j,inds[diff.argmin()]))
  return min(vals)
if __name__=="__main__":
 for n in range(2,7):
    print(n,[elem(line(n),i) for i in range((n+1)//2)])
 np.random.seed(54)
 for n in range(3,6):
    for m in range(500):
       g=rand(n,np.exp(np.random.uniform(-1,1,None if m%3==0 else n)),m%2)
       res=elem(g)
       if res[0]<-1e-6:
          print(n,m,res,g.P,g.c,flush=True)
          break

