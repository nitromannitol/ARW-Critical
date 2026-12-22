from pos import *
def test(P):
    H,p,A,B,R=op(P)
    n,m=len(P),len(p)
    if min(p)<1e-10:return
    a=A.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
    b=B.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
    t=lambda M:M.transpose(0,2,1)
    db=np.eye(m)-t(b)@b
    BM=(a+b)*.5
    dd=2*np.eye(m)-t(BM)-BM
    v=dd-t(BM)@dd@BM
    w=db-t(b)@db@b
    d=np.eye(m)-t(a)@a
    z=(d-t(a)@d@a)
    h=H.T*np.sqrt(p)
    F1=np.min((h@z*h).sum(-1))
    F2=np.min((h@w*h).sum(-1))
    F3=np.min((h@(d-np.einsum('ij,jab->iab',P,d))*h).sum(-1))
    return [np.linalg.eigvalsh(w).min(),np.linalg.eigvalsh(v).min(),F1,F2,F3]
np.random.seed(994)
for family in ['sym','dir','path','equalthree']:
    mins=np.full(5,1.);W=[None]*5
    for j in range(1800):
        n=np.random.randint(3,6)
        P=np.random.random((n,n))**5
        if family=='path':P=np.triu(np.tril(P,1),1)
        if family=='equalthree':
            P=np.zeros((n,n))
            for i in range(n):
                J=np.random.choice(np.delete(np.arange(n),i),2,replace=False)
                P[i,J]=.5
        if family in ['sym','path']:P=P+P.T
        P=P/(P.sum(1)[:,None]+np.random.random((n,1))**5)*.999
        try:z=test(P)
        except (ValueError,np.linalg.LinAlgError):continue
        if z is None:continue
        for k,x in enumerate(z):
            if x<mins[k]:W[k]=P.tolist();mins[k]=x
    print(family,mins,flush=True)
    for k,p in enumerate(W):
        if mins[k]<-1.e-3:print(k,p)
