from lor_scan import *
def M(n,tol=1e-7):
 p=sorted_stat(kernel([n]))[::-1]
 best=np.zeros(6)
 for k in range(4,n+1):
    s,i,y=indices(n,k)
    h=p[y]*(1.-np.eye(k))
    d=h*p[s,None,None]/p[i][:,:,None]/p[i][:,None,:]
    ds=h*h.sum(axis=(1,2))[:,None,None]/h.sum(1)[:,:,None]/h.sum(1)[:,None,:]
    for j,A in enumerate([h/h.max(axis=(1,2))[:,None,None],d,ds]):
        D=np.diff(np.diff(A,axis=1),axis=2);ix=np.arange(k-1)
        D[:,ix,ix]=0.
        h2=np.einsum('ij,mij->mi',1-np.eye(k-1),np.abs(D))
        T=np.diagonal(np.diff(np.diff(A,axis=1),axis=2),axis1=1,axis2=2)
        t=np.array([-D.min(),(h2+T).max()])
        best[2*j:2*j+2]=np.maximum(best[2*j:2*j+2],t)
    if k==n and n in [7,11]:
        print(n,'dist',np.round(d[0],3));print('H',np.round(np.diff(np.diff(d[0],axis=0),axis=1),4))
 print('res',n,best,flush=True)
if __name__=='__main__':
 for n in range(4,12):M(n)
