exec(open('work/tiltseek.py').read().split('np.random.seed(1177)')[0])
@lru_cache(None)
def testind(n,d):
    A=np.array(list(__import__('itertools').combinations(range(n),d)))
    s=(1<<A).sum(axis=1)
    u=np.where((s[:,None]&np.arange(2**n))==0)
    return (seq(d)@(1<<A).T).T[u[0],:]+u[1][:,None]
def checks(p,n):
 for d in range(3,min(n,5)+1):
    J=testind(n,d)
    z=p[J]*p[J[:,::-1]]
    z/=z.sum(1,keepdims=True)
    v=z*(seq(d).sum(1)-d/2)
    if d==3:
      w=v@seq(3)
    else: w=v@sets(d).T
    if w.min()<-1.e-7:
        a,b=np.unravel_index(w.argmin(),w.shape)
        return [d,w.min(),J[a].tolist(),z[a].tolist(),b]
np.random.seed(8564)
for kind in ['path','looppath','sym','loop','directed','reversible']:
 for n in range(3,8):
    total=0
    for it in range([0,0,0,700,10000,600,90,40][n]):
        P=extreme(n,np.random.uniform(.3,7),'path'in kind,'loop'in kind,it%2) if kind not in ('directed','reversible') else ex(kind,n-1)
        try:p=stationary(P)
        except Exception:continue
        if p.min()<1e-10:continue
        total+=1
        x=checks(p,n)
        if x is not None:
            try:s=sorted_stat(P)
            except Exception:continue
            r=checks(s,n)
            if r is not None:
                print(kind,n,r,P.tolist(),flush=True);break
    print(kind,n,total,flush=True)
