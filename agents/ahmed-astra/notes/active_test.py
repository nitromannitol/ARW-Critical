from idla import *
def test(n,s,full=False):
    p=np.linalg.inv(inverseKernel(n,(1-np.array(s))/np.array(s)))
    up=1; ones=1; vac=1; site=1
    for i in range(1<<n):
      for j in range(n):
        if (1<<j)&i:continue
        d=p[i+(1<<j)]-p[i]
        h=zeta(d); h0=-zeta(d[::-1])
        if h[1:].min() < -1e-10 or h0[1:].min() < -1e-10:
          return ('event',i,j,h[1:].argmin()+1,h[1:].min(), h0[1:].argmin()+1,h0[1:].min(),h[1<<np.arange(n)].min())
        if full:
          a,b=upper_set(-np.round(d*1e13)/1e13)
          if a>1e-10:return ('upset',i,j,a,b)
    return None
if __name__=='__main__':
 np.random.seed(233)
 for n in range(3,8):
    for j in range(1000):
      s=1/(1+np.exp(np.random.uniform(-7,7,n)))
      r=test(n,s,False)
      if r:
        print(n,s,r,flush=True)
        break
    else:print('passed',n,flush=True)
