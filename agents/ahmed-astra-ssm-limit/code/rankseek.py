from sym import *
exec(open('work/lor_holes.py').read().split('np.random.seed')[0])
@functools.lru_cache(None)
def choices(n,k):
 x=seq(n);w=x.sum(1)
 a=np.flatnonzero(w==k); b=np.flatnonzero(w==k+1)
 if len(a)>len(b):return
 if len(a)>15:return
 s=seq(len(a))
 t=s@(x[a,None,:]<=x[None,b,:]).all(axis=-1)
 return a,b,s,t>0
def rankfail(p,n):
 for k in range((n+1)//2):
    c=choices(n,k)
    if c is None:continue
    a,b,s,t=c
    for j,v in enumerate((p,p[::-1])):
        D=s@(v[a]/v[a].sum())-t@(v[b]/v[b].sum())
        if D.max()>1e-6:return [k,j,a[np.flatnonzero(s[D.argmax()])].tolist(),D.max()]
def tiltcheck(p,n):
 S=seq(n);y=S.sum(1)
 T=np.array([0.,.2,.5,1.,2.,4.])
 q=p[None,:]*np.exp(T[:,None]*y)
 q=q/q.sum(1)[:,None]
 z=(y-(q@y)[:,None])*q
 for j in range(n):
    u=z.reshape(len(T),2**j,2,-1).sum((1,3))[:,1]
    if u.min()<-1e-7:return [j,T[u.argmin()],u.min()]
np.random.seed(4385)
for kind in ['path','sym','loop','looppath','directed','reversible']:
 tests=[rankfail,tiltcheck]; done=[False]*2
 for n in range(3,8):
    total=0
    for it in range(1500 if n<=5 else 350):
        P=extreme(n,np.random.uniform(.3,5),'path'in kind,'loop'in kind,it%2) if kind not in ('directed','reversible') else ex(kind,n-1)
        try:p=stationary(P)
        except Exception:continue
        if p.min()<1e-9:continue
        total+=1
        for j,test in enumerate(tests):
            if done[j]:continue
            x=test(p,n)
            if x is not None:
                try:s=sorted_stat(P)
                except Exception:continue
                r=test(s,n)
                if r is not None:
                    print(kind,n,test.__name__,r,P.tolist(),flush=True)
                    done[j]=True
        if all(done):break
    print(kind,n,total,done,flush=True)
    if all(done):break
