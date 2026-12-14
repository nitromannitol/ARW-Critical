from idla import *
def gaps(n,c):
    a=np.broadcast_to(np.asarray(c),(n,))/2
    def weight(y): return a[y-1]
    @lru_cache(maxsize=None)
    def renew(l,r,p,q):
        v=1
        for j in range(p+1,q):
            v+=weight(j)*(r-l)/((j-l)*(r-j))*renew(j,r,j,q)
        return v
    def coef(x,y):
        # x=source and y=resulting list of vacant sites, excluding sinks
        add=len(y)-len(x)
        S=0
        for left in (0,1):
            right=add-left
            if right not in (0,1):continue
            xx=(0,)*(left+1)+x+(n+1,)*(right+1)
            yy=(0,)+y+(n+1,)
            term=1
            for i in range(1,len(yy)-1):
                if yy[i]!=xx[i]:
                    term*=-weight(yy[i])/abs(xx[i]-yy[i])
            for i in range(1,len(yy)):
                p=max(xx[i-1],yy[i-1]);q=min(xx[i],yy[i])
                if p>=q and not (p==q==0 or p==q==n+1):
                    term=0
                    break
                term*=renew(yy[i-1],yy[i],p,q)
            S+=term
        return S
    def conf(t):
        return tuple(i+1 for i in range(n) if not t>>i&1)
    return np.array([[coef(conf(s),conf(t)) for t in range(1<<n)] for s in range(1<<n)])
if __name__=='__main__':
 for n in range(1,9):
    c=1+np.arange(n)/10
    T=inverseKernel(n,c)
    R=gaps(n,c)
    x,y=np.unravel_index(abs(T-R).argmax(),T.shape)
    print(n,abs(T-R).max(),bin(x),bin(y),T[x,y],R[x,y])
