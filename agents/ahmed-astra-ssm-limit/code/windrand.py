from wind import *
np.random.seed(381)
for how in ['path','sym','directed']:
 w=(-2.,None)
 for r in range(5000):
    n=np.random.randint(3,7)
    if how=='path':
        P=np.zeros((n,n))
        for j in range(n-1):P[j,j+1]=P[j+1,j]=np.random.exponential()
    else:
        P=np.random.random((n,n))**3
        if how=='sym':P=P+P.T
    P=P/(P.sum(1)[:,None]+np.random.random((n,1))**8)
    P*=.995
    X,p=stat(P)
    if min(p)<1.e-9: continue
    D=p[np.argsort(X@2**np.arange(n)[::-1])]
    t,q=wind(D)
    if t>w[0]:w=(t,(q,P))
    if t>1.e-5:break
 print(how,r,w,flush=True)
