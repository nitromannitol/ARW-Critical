from finite import *
def meanM(G,p=None):
 if p is None:p=np.ones(G.n)
 f=(((np.arange(G.N)[:,None]>>np.arange(G.n))&1)*p).sum(1)
 c=G.K@f
 R=np.empty((G.n,G.N))
 for i in range(G.n):
    r=G.absorb[:,i]
    z=c*r[:,G.n]
    for j in range(G.n):z=z+r[:,j]*c[np.arange(G.N)|1<<j]
    R[i]=f-G.D@z
 return R
def testm(G):
 R=meanM(G);a=R@(G.pi[:,None]*R.T)
 b=(np.eye(G.n)-G.P)@a
 return a,b,b@(np.eye(G.n)-G.P.T)

def msect(G,p=None):
 if p is None:p=np.ones(G.n)
 R=meanM(G,p)
 f=(((np.arange(G.N)[:,None]>>np.arange(G.n))&1)*p).sum(1)
 m=(G.pi*f)@G.D
 Rl=np.stack([G.pi*f-G.add(m,i) for i in range(G.n)])
 return R@(G.pi[:,None]*R.T),Rl@R.T,Rl@(Rl/G.pi).T

if __name__=="__main__":
    print(testm(Graph([[0,.1],[.7,0]])))
    for G in (line(2),line(7)):
        print(msect(G)[0].diagonal(),msect(G)[1].diagonal())

