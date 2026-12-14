from actmom import *
def operators(g):
    M=[]
    for i in range(g.n):
        q=np.zeros((g.N,g.N))
        no=masks(g.n,i)
        q[:,no]=g.D[:,no]@np.linalg.inv(g.D[no,:][:,no])
        M.append(np.eye(g.N)-q/(1+g.c[i]))
    return M
def init(g,r):
    T=np.arange(g.N)[:,None]>>np.arange(g.n)&1
    return np.prod(np.where(T!=0,r,1-r),axis=1)
def words(g,n):
    a,b=0,g.n-1
    now=[(i,) for i in range(g.n)]
    for t in range(n):
        yield from now
        now=[w+(i,) for w in now for i in range(g.n) if g.P[w[-1],i]>0]
def ctest(g,r,n):
    p=init(g,r)
    M=operators(g)
    mu={():p}
    for w in words(g,n):
        mu[w]=mu[w[:-1]]@M[w[-1]]
    mass={w:v.sum() for w,v in mu.items()}
    cases=[(mass[w]/mass[w[:k]]/mass[w[k:]],w,k) for w in mass for k in range(1,len(w))]
    return min(cases),max(cases),max((a,w,k) for a,w,k in cases if len(set(w[:k])&set(w[k:]))==0)
if __name__=='__main__':
    for n in [3,5,7]:
        g=line(n)
        for r in [.5,.55,.63,.7,.95]:
            print(n,r,ctest(g,r,9))

