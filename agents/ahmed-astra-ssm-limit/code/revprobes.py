from cov import *
def marginal(X,p,indices):
    m=len(indices)
    return np.bincount(X[:,indices].astype(int)@(1<<np.arange(m-1,-1,-1)),p,minlength=1<<m)
def probe(P,dp,hmin):
    m=len(P); b=np.array(list(itertools.product([0,1],repeat=m)))
    s=1-2*b
    z=np.linalg.solve(np.eye(m)-s[:,:,None]*P,s*(1-P.sum(1)))
    F=np.prod(np.where(b[None,:,:],z[:,None,:],1.),axis=-1)
    if np.linalg.cond(F)>1e7 or abs(dp.sum())>1.e-10:return None
    v=b@np.linalg.inv(np.eye(m)-P)
    a=F@dp.T
    G=np.linalg.solve(F.T,v)
    return (1-F*np.prod(z,axis=1)[:,None]**hmin).T@(a[:,None]*G)
def allmodes(D,dp):
    for t in [.17,.613579,.9537]:
        Q=D*t
        yield t,Q
    for seed in range(4):
        n=len(D)
        r=np.random.RandomState(seed)
        a=r.uniform(.03,1,(n,n)); a=np.maximum(a,a.T)
        a/=np.max(a,axis=1)[:,None]
        Q=D*a*.984
        yield 'rev'+str(seed),Q
def run(box):
    P=kernel(box);n=len(P);X,p=stat(P)
    line=len(box)==1
    worst={0:[1,None],1:[1,None]}; frac=[1,None]; neg=0
    for x in ([n-1] if line else range(n)):
        Y,r=stat(np.delete(np.delete(P,x,axis=0),x,axis=1))
        mp=p@X; mm=r@Y
        mov=np.delete(mp,x)-mm
        neg=min(neg,mov.min())
        for b in range(1,1<<n):
            if b&(1<<x):continue
            D=[i for i in range(n) if b&(1<<i)]
            if len(D)>6:continue
            Q=P[np.ix_(D,D)]
            if np.min(np.linalg.matrix_power(np.eye(len(D))+Q,len(D)))==0:continue
            I=[i-int(i>x) for i in D]
            dp=marginal(X,p,D)-marginal(Y,r,I)
            if np.sum(abs(dp))<2e-9:continue
            a=np.sum(mov[I])/np.sum(abs(dp))
            if a<frac[0]:frac=[a,(x,D)]
            for lab,M in allmodes(Q,dp):
                for hh in range(2):
                    result=probe(M,dp,hh)
                    if result is None:continue
                    i,w=np.unravel_index(result.argmin(),result.shape)
                    if result[i,w]<worst[hh][0]:worst[hh]=[result[i,w],(x,D,i,w,lab)]
    print(box,neg,frac,worst,flush=True)
if __name__=='__main__':
    for n in range(3,11):run([n])
    for box in [[2,2],[2,3],[2,4],[3,3],[2,2,2]]:run(box)
