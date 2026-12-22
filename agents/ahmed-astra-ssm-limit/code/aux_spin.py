from cov import *
def spin(P):
    n=len(P)
    S=1-2*np.array(list(itertools.product([0,1],repeat=n)))
    T=np.eye(n)-S[:,:,None]*P
    w=1/np.linalg.det(T)
    prob=w/w.sum()
    G=np.linalg.inv(T)
    K=np.einsum('s,sab->ab',prob,G/np.diagonal(G,axis1=1,axis2=2)[:,None,:])
    esc=np.einsum('s,sab,sb->a',prob,G,S*(1-P.sum(1)))
    return K,esc,S.T@(prob[:,None]*S),np.linalg.solve(np.eye(n)-P,np.eye(n)),1/(np.linalg.det(np.eye(n)-P)*w.sum())
if __name__=='__main__':
 for box in [[2],[5],[10],[13],[2,3],[3,4],[2,2,2]]:
    K,e,U,G,p=spin(kernel(box))
    i=len(G)//2
    w=np.linalg.solve(K,1-e)
    print(box,'p',p,'err',np.abs(K.T-K).max(),'sum',K.sum(axis=1)[i],flush=True)
    for c in [K[i],e,w,U[i],(K@np.diag(w))[i]]:print(np.round(c,5))
