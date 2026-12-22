from test import *
import itertools
def binary(p):
    n=len(p)
    states=np.array(list(itertools.product([0,1],repeat=n)))
    s=1.-2*states
    a=np.eye(n)-s[:,:,None]*p
    z=np.linalg.solve(a,s*(1-p.sum(1)))
    c=np.prod(np.where(states[None,:,:],z[:,None,:],1),axis=2)
    out=np.linalg.inv(c)
    pr=out[:,0]
    assert min(pr)>-1e-9
    L=states@G(p)
    centered=L-pr@L
    return np.einsum('ia,ij,ib->jab', c@(pr[:,None]*centered),1-z,out.T@L)
def second(p,k):
    n=Net(p,rule('thr',a=k) if k else rule('ARW'))
    L=n.heights()@n.G
    return np.array([((L-n.pi()@L).T*n.pi())@n.H(j) for j in range(len(p))])
if __name__=='__main__':
    for name,p,U,k,t in tests():
        q=pair(p,U,t)
        for h in (q,p):
            try:
                if len(h)>5:continue
                r=binary(h) if k==2 else second(h,k)
                if k==2 and len(h)<5:print('err',np.max(abs(r-second(h,k))))
            except np.linalg.LinAlgError:r=second(h,k)
            print(name,len(h),r.min(),np.unravel_index(r.argmin(),r.shape))
