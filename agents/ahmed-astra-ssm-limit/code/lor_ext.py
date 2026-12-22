from lor_scan import *
def extreme(n,r,path,loops,close):
    w=np.exp(np.random.uniform(-r,r,size=(n,n)))
    w=np.triu(w,1)
    if path:w=w*(np.arange(n)[None,:]==np.arange(n)[:,None]+1)
    w=w+w.T
    d=w.sum(1)+np.exp(np.random.uniform(-2*r,-.5*r if close else r,size=n))
    P=w/np.maximum(d[:,None],d[None,:])
    if loops:P+=np.diag((1-P.sum(1))*(1-np.exp(np.random.uniform(-r,0,size=n))))
    return P
np.random.seed(250)
for kind in ['path','looppath','sym','loop']:
    best=-1
    for n in (3,4,5,6):
        L=False
        for j in range(1000):
            P=extreme(n,np.random.rand()*4+1,'path'in kind,'loop'in kind,j%2)
            try:p=stationary(P)
            except Exception:continue
            if p.min()<1e-9:continue
            for h,z in enumerate((p,p[::-1])):
                a,t=test_lor(z,1e7)
                if a>best:
                    if a>1e-4:
                        p=sorted_stat(P)
                        b,s=test_lor(p[::-1] if h else p,1e7)
                        if b<=1e-4:continue
                        print(kind,n,h,b,s,P.tolist(),flush=True);L=True
                    best=a
                if L:break
            if L:break
        if L:break
    print(kind,best,flush=True)
