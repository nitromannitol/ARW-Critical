from coverpin import *
def screen(P,check=True):
 X,p=stat(P)
 n=P.shape[0]
 D=p[np.argsort(X@2**np.arange(n)[::-1])].reshape([2]*n)
 w=(-2.,None)
 for i in range(n if check else 1):
    j=np.random.choice(n,i,replace=False).tolist()
    r=[l for l in range(n) if l not in j]
    for k in r:
        A=D.transpose(j+[k]+[l for l in r if l!=k])
        for a,d in enumerate(A.reshape(2**i,-1)):
            if np.min(d)<1.e-9:continue
            t,s=cover(d)
            if t>w[0]:w=(t,(i,j,a,k,s))
            if t>1.e-6:return w
 return w
if __name__=='__main__':
 np.random.seed(461)
 for box in [(2,2),(2,3),(3,3),(2,2,2),(2,4)]:
    print(box,screen(kernel(box)),flush=True)
 for how in ['path','tree','all','directed']:
    w=(-2.,None)
    for z in range(500):
        n=np.random.randint(3,7)
        if how=='path':
            P=np.zeros((n,n))
            for j in range(1,n):P[j-1,j]=P[j,j-1]=np.random.exponential()
        elif how=='tree':
            P=np.zeros((n,n))
            for j in range(1,n):
                l=np.random.randint(j);P[l,j]=P[j,l]=np.random.exponential()
        else:
            P=np.random.random((n,n))**4
            if how=='all':P=P+P.T
        P=P/(P.sum(1)[:,None]+np.random.random((n,1))**6)
        P*=.997
        t,q=screen(P)
        if t>w[0]:w=(t,(q,P))
        if t>1.e-6:break
    print(how,z,w,flush=True)
