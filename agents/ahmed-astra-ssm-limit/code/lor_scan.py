from sym import *
@functools.lru_cache(None)
def indices(n,k):
    X=seq(n)
    S=np.where(X.sum(axis=1)==n-k)[0]
    d=1<<np.array([np.flatnonzero(1-X[s,::-1]) for s in S])
    i=S[:,None]+d
    ij=i[:,:,None]|i[:,None,:]
    return S,i,ij
def test_lor(p,fac=2):
    n=int(np.log2(len(p)))
    best=-1.e6;idx=None
    for k in range(2,n+1):
        S,i,ij=indices(n,k)
        if ((p[S]<=0).any() or (p[i]<=0).any()):return -1.e6,None
        H=p[ij]*(1-np.eye(k))*p[S,None,None]/(p[i][:,:,None]*p[i][:,None,:])-(1-1/(k+n*(fac-1)))
        w=np.linalg.eigvalsh(H)[:,-1]
        if w.max()>best:best=w.max();idx=S[w.argmax()]
    return best,idx
def main():
    np.random.seed(77)
    for kind in ['directed','undirected','tree','sym','loop','sympath']:
        best=-1
        for n in [3,4,5,6,7]:
            L=0
            for j in range({3:200,4:500,5:500,6:200,7:40}[n]):
                P=sym(n,2,loop=.85 if kind=='loop' else 0,path=(kind=='sympath')) if kind in ['sym','sympath','loop'] else ex(kind,n-1)
                try:p=stationary(P)
                except Exception: continue
                if p.min()<1.e-10:continue
                for h,z in enumerate([p,p[::-1]]):
                    v,t=test_lor(z,1.e7)
                    if v>best:
                        if v>1.e-4:
                            try:q=sorted_stat(P)
                            except Exception:continue
                            u,s=test_lor(q if not h else q[::-1],1.e7)
                            if u<1.e-4:continue
                            print(kind,n,h,v,t,P.tolist(),flush=True);L=1
                        best=v
                    if L:break
                if L:break
            if L:break
        print('result',kind,best,flush=True)
    for box in [[9],[10],[11],[3,3],[2,5],[2,2,2]]:
        p=sorted_stat(kernel(box))
        print('box',box,[test_lor(z,f) for z in (p,p[::-1]) for f in (2,1.e7)],flush=True)
if __name__=='__main__':main()
