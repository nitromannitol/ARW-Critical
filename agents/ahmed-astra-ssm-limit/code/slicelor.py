from lor_scan import *
def slice_lor(p):
    n=int(np.log2(len(p)));best=-1.e6;idx=None
    for k in range(4,n+1):
        S,i,ij=indices(n,k)
        H=p[ij]*(1-np.eye(k))
        H/=H.sum(1)[:,:,None]
        w=np.sort(np.linalg.eigvals(H).real)[:,-2]
        if w.max()>best:best=w.max();idx=S[w.argmax()]
    return best,idx
if __name__=='__main__':
    np.random.seed(767)
    for box in [(m,) for m in range(4,12)]+[(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
        p=sorted_stat(kernel(box))
        print('box',box,slice_lor(p),slice_lor(p[::-1]),flush=True)
    exec(open('work/lor_holes.py').read().split('np.random.seed')[0])
    for kind in ['path','sym','loop','directed','reversible']:
        best=-2
        for n in range(4,8):
            for t in range(2600 if n<=5 else 350):
                P=extreme(n,np.random.uniform(.1,5),kind=='path',kind=='loop',t%2) if kind in ('path','sym','loop') else ex(kind,n-1)
                try:p=stationary(P)
                except Exception:continue
                if p.min()<1.e-9:continue
                for h,z in enumerate([p,p[::-1]]):
                    v,k=slice_lor(z)
                    if v>best:
                        if v>1e-5:
                            try:q=sorted_stat(P)
                            except Exception:continue
                            w,i=slice_lor(q if h==0 else q[::-1])
                            if w<1e-5:continue
                            print(kind,n,h,w,i,P.tolist(),flush=True)
                        best=v
                if best>1e-5:break
            if best>1e-5:break
        print('result',kind,best,flush=True)
