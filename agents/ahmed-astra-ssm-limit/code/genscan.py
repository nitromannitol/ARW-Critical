from generations import *
def rand(kind,n):
    if kind=='line':
        return kernel([n])
    g=np.random.random((n,n))**3
    if kind=='symmetric':
        g=g+g.T;return g/max(g.sum(axis=1))/(1+np.random.rand())
    if kind=='biased':
        g=g+g.T
    elif kind=='bipartite':
        g=(g+g.T)*(np.arange(n)[:,None]%2!=np.arange(n)[None,:]%2)
    return g/(g.sum(1)+np.random.random(n)**3)[:,None]
if __name__=='__main__':
    np.random.seed(1877)
    for kind in ['line','bipartite','biased','symmetric','directed']:
        for multi in [False,True]:
            count=[0]*3
            for it in range(150 if kind!='line' else 4):
                n=np.random.randint(2,5) if kind!='line' else it+2
                P=rand(kind,n)
                H=np.eye(n,dtype=int)
                if multi:H=np.array([a+b for i,a in enumerate(H) for b in H[i+1:]])
                Y=scan(P,H,8)
                for t in range(3):
                    R=Y[:,:,n*t:n*(t+1)]
                    if R.min()< -1.e-7:
                        i,j,k=np.unravel_index(R.argmin(),R.shape)
                        if count[t]==0: print(kind,multi,t,R[i,j,k],H[i],j+1,k,P.tolist(),flush=True)
                        count[t]+=1
            print('done',kind,multi,count,flush=True)
