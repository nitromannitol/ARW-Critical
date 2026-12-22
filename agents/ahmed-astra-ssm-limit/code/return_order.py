from endpoint import *
def cdf(P,source,exit,p=1.,a=1):
    n=len(P)
    N=engine.Net(P,engine.rule('SSM'))
    start={}
    for s,wt in zip(N.stable,N.pi()):
        h=np.array(s).astype(int)
        pend=np.zeros(len(h),dtype=int)
        pend[source]=2*((h[source]+a)//2)
        h[source]=(h[source]+a)%2
        start[tuple(h),tuple(pend)]=wt
    probs=N.absorb(start,{(exit,n)},n+a)
    return np.cumsum([m.sum() for m in probs])
np.random.seed(520)
for kind in ('undirected','tree','symmetric','lattice'):
 for n in range(2,7):
    best=0.
    for _ in range((40 if n<5 else 5) if kind!='lattice' else 2):
        if kind=='lattice':
            P=kernel([n+1])
        else:
            raw=np.exp(np.random.uniform(-4,4,size=(n+1,n+1)))
            if kind=='tree':raw=np.triu(raw,1)*(np.arange(n+1)[None,:]-np.arange(n+1)[:,None]==1)
            raw=raw+raw.T
            np.fill_diagonal(raw,0.)
            d=raw.sum(1)+np.exp(np.random.uniform(-4,4,size=n+1))
            if kind=='symmetric':d[:]=d.max()
            P=raw/d[:,None]
            P[0,n]=P[n,0]=0
        for a in (1,2,4):
            L=cdf(P[:n,:n],0,0,a=a)
            R=cdf(P,0,0,a=a)
            diff=max(R[:-1]-L)
            if diff>best+1e-12:
                best=diff
                if best>1e-7:print(kind,n,'violation',diff,P.tolist(),a,L,R,flush=True);break
        if best>1e-7:break
    print(kind,n,'best',best,flush=True)
    if best>1e-7:break
