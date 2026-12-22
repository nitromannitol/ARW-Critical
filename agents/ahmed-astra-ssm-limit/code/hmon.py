from projbound import *
def hm(P,i):
    n=len(P)
    s=1-2*np.array(list(itertools.product([0,1],repeat=n)))
    v=np.linalg.solve(np.eye(n)-s[:,:,None]*P,s*(1-P.sum(1)))
    F=np.prod(np.where(s[None,:,:]<0,v[:,None,:],1),axis=-1)
    if np.linalg.cond(F)>1.e9: raise ValueError()
    pi=np.linalg.solve(F,np.eye(1,len(s))[0])
    L=np.linalg.inv(np.eye(n)-P)[:,i]
    H=exitweight(P,i)/pi
    z=np.array([H[s[:,j]>0]-H[s[:,j]<0] for j in range(n)])
    return L,z
if __name__=='__main__':
 for box in [[i] for i in range(2,10)]+[[2,2],[2,3],[2,4],[2,2,2]]:
    try:
        L,z=hm(kernel(box)*.99252,0)
        print(box,'low',np.round(z.min(1)/L,4),'high',np.round(z.max(1)/L,4),flush=True)
    except Exception as e: print(e,flush=True)
