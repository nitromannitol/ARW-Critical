from dirinsert import *
for n in [2,3,4,5,6,7]:
    P=.998*kernel([n]);i=n//2;X,p,A,B,_=op(P);N=len(p)
    C=(A[i]+B[i])[:,X[:,i]==0]/2
    I=np.delete(np.arange(n),i);Q=P[I][:,I]+P[I,i,None]*P[i,I]/(1-P[i,i])
    Z,v,Au,Bu,_=op(Q); D=np.diag(p)-(C*v)@C.T
    L=(B-A).sum(0).T;E=(D@L+L.T@D)/2
    print(n,np.linalg.inv(np.eye(n)-P).diagonal().max(),E.max(), ((E-np.diag(E.diagonal()))>1.e-8).sum())
    if n==3: print(np.round(np.stack([E,D]),4))
