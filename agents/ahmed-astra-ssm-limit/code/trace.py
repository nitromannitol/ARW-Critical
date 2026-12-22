import numpy as np,itertools
from cov import kernel,stat
def compare(P):
    n=len(P)
    X,p=stat(P)
    for i in range((n+1)//2):
        A=np.delete(np.arange(n),i)
        T=P[np.ix_(A,A)]+np.outer(P[A,i],P[i,A])/(1-P[i,i])
        Y,y=stat(T)
        delta=y@Y-(p@X)[A]
        a=Y.T@(y[:,None]*Y)
        b=X.T@(p[:,None]*X)
        d=a-b[np.ix_(A,A)]
        u=delta[None,:]+delta[:,None]-d
        print(i, np.round(delta,7),round(d.min(),7),round(u.min(),7),flush=True)
for box in [[n] for n in range(2,11)]+[[2,3],[3,3]]:
    print(box,flush=True)
    compare(kernel(box))
