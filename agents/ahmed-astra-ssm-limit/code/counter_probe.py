from monoprobe import *
for a in [1e-6,1e-5,1e-4,.001,.01,.02,.08,.15,.5,1]:
 P=np.array([[0,a,0,0],[.96,0,.04,0],[0,.9,0,.08],[0,0,.85,0]])
 for z in [0.,.5,.9,.99]:
    def val(n):
        T=P[:n,:n]
        X=seq(n)
        s=1-2*X.astype(float)
        s[:,0]=1-(1-z)*X[:,0]
        V=np.linalg.solve(np.eye(n)-s[:,:,None]*T,s*(1-T.sum(1)))
        G=(V@T.T+(1-T.sum(1)))*(1-2*X)
        F=np.prod(np.where(X[None,:,:],G[:,None,:],1),axis=2)
        return np.linalg.solve(F,np.eye(1,2**n)[0])@X[:,0]
    print(a,z,val(4)-val(3))
