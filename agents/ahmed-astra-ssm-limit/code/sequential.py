from projbound import *
def run(P):
 n=len(P);X=np.array(list(itertools.product([0,1],repeat=n)))
 sign=1-2*X;k=1-P.sum(1)
 G=np.linalg.inv(np.eye(n)-P)
 g0=np.linalg.inv(np.eye(n)[None,:,:]-sign[:,:,None]*P)
 val=(g0@(sign*k)[:,:,None])[:,:,0]
 F=np.prod(np.where(X[None,:,:],val[:,None,:],1.),axis=-1)
 if np.linalg.cond(F)>5.e7:raise ValueError
 inv=np.linalg.inv(F);p=inv[:,0]
 A=inv@(val.T[:,:,None]*F)
 H1=0
 for i in range(n):
    pos=X[:,i]==1
    H1+=g0[:,i,:]*val*(F[:,~pos]@p[pos])[:,None]
 H1[0]=0. # center departure reward measure
 H=-inv@H1
 def paired(u):
    R=np.tensordot(u,A,axes=(0,0))-u.sum()*np.eye(len(p))
    M=(X@G).T@R@R@H
    return M
 return paired
def test(P):
 n=len(P);G=np.linalg.inv(np.eye(n)-P)
 for transp in [False,True]:
    M=[]
    if not transp:
        fn=run(P)
        M=[fn(z) for z in np.eye(n)]
    else:
        for i in range(n):
            S=np.delete(np.arange(n),i)
            T=P[np.ix_(S,S)]+np.outer(P[S,i],P[i,S])/(1-P[i,i])
            fn=run(T)
            D=np.zeros((n,n));D[np.ix_(S,S)]=fn(P[i,S]/(1-P[i,i]))
            M.append(D)
    R=np.array(M)/(G[:,None,:]*G[:,:,None])
    y=np.unravel_index(R.argmax(),R.shape)
    sign=R.max()
    diag=np.diagonal(R,axis1=1,axis2=2)
    print(n,'transp',transp,'max',round(sign,6),y,'diag',round(diag.max(),5),'min',round(R.min(),4),flush=True)
    if n==5 and transp: print('i2',np.round(R[2],4))
if __name__=='__main__':
 for box in [[n] for n in range(2,9)]+[[2,2],[2,3],[2,4],[2,2,2]]:
    try:test(.985*kernel(box))
    except (ValueError,np.linalg.LinAlgError) as e:print('skip',e)
