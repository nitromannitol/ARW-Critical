from cov import *
for box in [[i] for i in range(2,12)]+[[2,2],[2,4],[3,3],[2,2,2]]:
    P=kernel(box)
    X,p=stat(P)
    c=np.bincount(X.sum(1).astype(int),weights=p)
    r=np.roots(c)
    print(box,'maxRe',r.real.max(),'minabs',min(abs(r)),np.round(r,3),flush=True)
