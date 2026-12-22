from gradparam import *
import ast
for l in open('work/gradparam.txt'):
    if not l.startswith('possible'):continue
    P=np.array(ast.literal_eval(l[l.index('[['):]))
    n=len(P)
    X,G,v,C,pi,grad,R,L=spec(P,np.arange(n))
    D,B,G=mat(P,np.arange(n))
    p=stationary(P)@(1-seq(n))
    ref=G.T[:,:,None]*G[:,None,:]/np.diag(G)[:,None,None]
    L=np.maximum(D/p[:,None,None],-D/(1-p)[:,None,None])/np.maximum(ref,1.e-12)
    ii=np.arange(n)
    L[ii,ii,:]=0;L[ii,:,ii]=0
    x,i=np.unravel_index(np.diagonal(L,axis1=1,axis2=2).argmax(),(n,n))
    F=np.prod(np.where(X[None,:,:],v[:,None,:],1.),axis=-1)
    print('P',l[:24],n,x,i,np.linalg.cond(F),L[x,i,i],p[x],D[x,i,i],ref[x,i,i])
    try:
        a=sorted_stat(P)@(1-X[:,x])
        P[i,i]+=1e-5
        b=sorted_stat(P)@(1-X[:,x])
        print('num',a,(b-a)*1e5)
    except Exception:pass
