from genscan import *
def test(P,maxsteps,randpair=False):
    n=len(P)
    e=np.eye(n,dtype=int)
    H=[np.zeros(n,dtype=int)]+list(e)
    if randpair:H=H[0:1]+[e[np.random.randint(n)]]
    T=np.array([b+k*a for i,a in enumerate(e) for b in H if b[i]==0 for k in range(3)])
    L=np.unique(T,axis=0)
    Lindex={tuple(s):j for j,s in enumerate(L)}
    d=scan(P,L,maxsteps)
    A=d[[Lindex[tuple(s)] for s in T]].reshape(-1,3,maxsteps,3*n)
    M=A[:,1]-0.5*(A[:,0]+A[:,2])
    return T[1::3],M[:,:,n:2*n],M[:,:,2*n:]
if __name__=='__main__':
    np.random.seed(13417)
    for kind in ['line','bipartite','biased','symmetric','directed']:
        seen=[False,False,False,False]
        for it in range(4 if kind=='line' else 120):
            n=it+2 if kind=='line' else np.random.randint(2,4)
            P=rand(kind,n)
            h,M,E=test(P,9)
            for j,Y in enumerate([M,E]):
                for k,a in enumerate((1,2)):
                    R=Y[h.sum(1)==a]
                    r,b,c=np.unravel_index(R.argmin(),R.shape)
                    if not seen[2*j+k] and R.min()< -1.e-7:
                        print(kind,j,k,round(R.min(),9),h[h.sum(1)==a][r],b+1,c,P.tolist(),flush=True)
                        seen[2*j+k]=True
            if all(seen):break
        print('done',kind,seen,flush=True)
