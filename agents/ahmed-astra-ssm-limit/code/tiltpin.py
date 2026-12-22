exec(open('work/tiltpair.py').read().split('np.random.seed(8564)')[0])
def pin(p,n,H):
 b=1.
 for d in range(3,n+1):
    J=testind(n,d)
    z=p[J]
    s=seq(d);a=s.sum(1)
    for h in H:
      w=z*np.exp(h*a)
      w/=w.sum(1,keepdims=True)
      u=w@s;v=(w*a[None,:])@s-(w@a)[:,None]*u
      diff=v/(u*(1-u))
      if diff.min()<b:
         m,j=np.unravel_index(diff.argmin(),diff.shape)
         b=diff[m,j]
         sol=[b,h,d,j,J[m,0],J[m,-1]]
 return sol if b<1 else [1]
H=np.array([0.,.4,1.,2.,4.])
if __name__=='__main__':
 np.random.seed(1913)
 for n in range(3,12):
    p=sorted_stat(intflow.kernel([n]))
    print('interval',n,pin(p,n,H),flush=True)
 for kind in ['path','looppath','sym','loop','directed','reversible']:
  for n in range(4,9):
    best=[1]
    for it in range([0,0,0,0,1100,900,500,120,50][n]):
        P=extreme(n,np.random.uniform(.3,6),'path'in kind,'loop'in kind,it%2) if kind not in ('directed','reversible') else ex(kind,n-1)
        try:p=stationary(P)
        except Exception:continue
        if p.min()<1e-10:continue
        x=pin(p,n,H)
        if x[0]<best[0]: best=x
        if x[0]<-1e-6:
            try:s=sorted_stat(P)
            except Exception:continue
            r=pin(s,n,H)
            if r[0]<-1e-6:
                print(kind,n,r,P.tolist(),flush=True);break
    print(kind,n,best,flush=True)
