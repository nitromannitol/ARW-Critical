from cutcost import *
from sym import sym
np.random.seed(441)
def test(P,i,all2=True):
    n=len(P);U=np.delete(np.arange(n),i)
    X,p=stat(P);Y,q,A,B,R=op(P[np.ix_(U,U)])
    if min(q)<1.e-10:return
    m=len(U);r=np.zeros(len(q))
    np.add.at(r,(X[:,U]@2**np.arange(m)[::-1]).astype(int),p)
    if min(r)<1.e-10:return
    G=np.linalg.inv(np.eye(m)-P[np.ix_(U,U)])
    T=np.eye(len(r))-A
    E=(T@r)@Y@G
    if all2:
        F=(A@(A@r).T).transpose(0,2,1)
        E2=(r-F)@Y@G
    else:E2=E
    return [(v.min(),np.unravel_index(v.argmin(),v.shape))for v in [E,np.diag(E),E2]]
for H in ['path','random','sym','directed']:
    w=[(0,None)]*3
    for z in range(4000):
        n=np.random.randint(3,7)
        if H=='path':
            P=sym(n,scale=3,loop=0.,path=True)
        elif H=='sym':
            P=sym(n,scale=3,loop=.5,path=False)
        else:
            P=np.random.random((n,n))**3
            if H=='random':P+=P.T
            P=P/(P.sum(1)[:,None]+np.random.random((n,1))**5)
        P=P*.997;i=np.random.randint(n)
        try:L=test(P,i)
        except (ValueError,np.linalg.LinAlgError):continue
        if L is None:continue
        for j,(t,q) in enumerate(L):
            if t<w[j][0]:w[j]=(t,(i,q,P.copy()))
        if max(z[0] for z in w)<-2.e-5:break
    print(H,z,w,flush=True)
