from reproduce import *
import itertools,scipy.special as math
def marks(p,t):
    a,b=np.array(list(p)), np.array(list(p.values()))
    v=np.zeros(a.sum(axis=1).max()+1)
    for xx,pr in zip(a,b):
        z=np.array([pr])
        for i,n in enumerate(xx):
            for _ in range(n):
                z=np.convolve(z,[1-t[i],t[i]])
        v[:len(z)]+=z
    return v
def check(a,b,Q,detail=False):
    g=G(Q)
    print('M',(mean(b)-mean(a))@g)
    for w in range(len(Q)):
        t=g[:,w]/g[w,w]
        d=marks(b,t)-marks(a,t)
        r=np.cumsum(d[::-1])[::-1][1:]
        f=np.array([sum(math.comb(i,j)*d[i] for i in range(j,len(d))) for j in range(1,len(d))])
        print(w,'min tail %.6g, min factorial/binomial %.6g'%(min(r),min(f)),'tails',r if detail else '')
    print('all exits min tail',min(np.cumsum((marks(b,np.ones(len(Q)))-marks(a,np.ones(len(Q))))[::-1])[:-1]))
def test():
    for T,P,U,r,Q in examples():
        print(T,r);a,b=pi(Q,r),lib.marg(pi(P,r),U);check(a,b,Q,True)
    print('one-site stationary against itself'); a=pi(np.zeros((1,1)));check(a,a,np.zeros((1,1)))
    for T,P,V,U in list(nested())[1:]:
        print(T);Q=restrict(P,V);check(pi(Q),lib.marg(pi(P),V),Q)
if __name__=='__main__':test()
