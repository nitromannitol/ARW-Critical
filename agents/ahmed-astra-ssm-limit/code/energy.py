from pos import *
for dim in [[2],[3],[4],[5],[6],[2,2],[2,3],[2,2,2]]:
    P=.989*kernel(dim)
    H,p,A,B,R=op(P)
    n,m=len(P),len(p)
    if min(p)<1e-10:continue
    a=A.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
    b=B.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
    t=lambda M:M.transpose(0,2,1)
    d=np.eye(m)-t(a)@a
    d2=np.eye(m)-t(b)@b
    v=d-t(a)@d@a
    w=d2-t(b)@d2@b
    z=d-np.einsum("ij,jab->iab",P,d)
    e=np.eye(m)-.5*(a+t(a))
    lap=e-np.einsum("ij,jab->iab",P,e)
    msk=H.T*np.sqrt(p)
    print(dim,'eig min',*[round(np.linalg.eigvalsh(M).min(),6)for M in [v,w,z,lap]],'local min',*[round(np.min((msk@M*msk).sum(-1)),6)for M in [v,w,z,lap]])
