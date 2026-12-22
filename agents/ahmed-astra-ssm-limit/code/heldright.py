from pos import *
def jmat(P,j):
 n=len(P);H,p,A,_,_=op(P)
 Q=np.delete(np.delete(P,j,axis=0),j,axis=1)
 Y,pi,C,_,_=op(Q)
 q=p[H[:,j]==0]+p[H[:,j]==1];E=(q-C@q)@Y
 J=E@np.linalg.inv(np.eye(n-1)-Q)
 return E,J
if __name__=='__main__':
 np.random.seed(1114)
 for shape in [[n]for n in range(3,9)]+[[2,2],[2,3],[2,4],[2,2,2]]:
    try:
        P=.98433*kernel(shape);z=[jmat(P,j) for j in range(len(P))]
        print(shape,min(E.min()for E,J in z),min(np.linalg.eigvalsh(J+J.T)[0] for E,J in z),flush=True)
    except ValueError:pass
 for kind in ['bip','full','path','rev','diag']:
    best=[0,0,0];example=[None]*3
    for r in range(2500):
        n=np.random.randint(3,7);P=np.random.rand(n,n)**np.random.uniform(1,4)
        if kind!='diag':np.fill_diagonal(P,0)
        if kind=='bip':P*=np.indices(P.shape).sum(0)%2
        if kind=='path':P*=abs(np.arange(n)[None,:]-np.arange(n)[:,None])==1
        P+=P.T.copy()
        if kind=='rev':P*=.987/(P.sum(1)+np.random.rand(n)**2)[:,None]
        else:P*=.987/P.sum(1).max()
        try:E,J=jmat(P,0)
        except ValueError:continue
        for k,v in enumerate([E.min(),np.linalg.eigvalsh(J+J.T)[0],J.min()]):
            if v<best[k]:best[k]=v;example[k]=(P.tolist(),E.tolist(),J.tolist())
    print(kind,best,flush=True)
    for k,v in enumerate(best):
        if v< -1e-6:print('bad',k,example[k])
