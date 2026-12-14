from finite import *
def marked(g,i,frac=1):
   # mark incoming sink i
   Q=g.remove(i,'kill');K=g.remove(i,'');
   col=np.delete(g.P[:,i],i)*frac
   K.exit=Q.exit-col
   return Q,K
def test(g,i,j):
   Q,K=marked(g,i)
   p=K.apply(Q.pi,j)
   a=np.arange(Q.N)[:,None]>>np.arange(Q.n)&1
   return Q.qs(p).max(), (p/p.sum()@a-Q.pi@a).min(), (K.apply(p,j).sum()-p.sum()**2)
if __name__=='__main__':
 for n in range(3,9):
    g=line(n)
    tests=np.array([test(g,i,j) for i in range(n) for j in range(n-1)])
    print(n,tests.min(axis=0),tests.max(axis=0))
 for n in range(3,7):
    ps=np.array([test(rand(n),0,0) for t in range(100)])
    print(n,ps.min(axis=0),ps.max(axis=0))

