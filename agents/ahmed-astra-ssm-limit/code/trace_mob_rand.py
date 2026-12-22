from trace_mob import *
np.random.seed(380)
for how in ['path','sym','dir','dense']:
 w=(2.,None)
 for it in range(500):
    n=int(np.random.choice([2,3,4,5]))
    if how=='path':
        P=np.zeros((n,n))
        for j in range(n-1):P[j,j+1]=P[j+1,j]=np.random.exponential()
    else:
        P=np.random.rand(n,n)**6
        if how!='dir':P=P+P.T
        if how!='dense':np.fill_diagonal(P,0)
    P=P/(P.sum(1)[:,None]+np.random.random((n,1))**3)
    P*=np.random.uniform(.6,.999)
    t,s=mob(P)
    if t[0]<w[0]:w=(t[0],(t,P))
    if t[0]<-1.e-7:break
 print(how,it,w,flush=True)
