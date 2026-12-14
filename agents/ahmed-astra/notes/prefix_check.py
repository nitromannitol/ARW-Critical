"""Checks for prefix.tex by a separate weighted addition calculation. Row measures."""
from finite import *
from jointder import sigma

class Weighted(Graph):
 def __init__(self,g,r,t):
    self.g=g
    self.z=np.exp(t*r)
    self.cscale=(g.c*self.z[:,0]+self.z[:,1])/(1+g.c)
    Graph.__init__(self,g.P*self.cscale[:,None],g.c,g.exit*self.cscale)
 @cached_property
 def D(self):
    g=self.g
    D=np.zeros((g.N,g.N));D[0,0]=1
    coef=np.column_stack([np.diag((1+g.c)/self.z[:,0])-g.c[:,None]*g.P,-g.c*g.exit])
    for m in range(1,self.N):
       x=(m&-m).bit_length()-1;last=m^(1<<x)
       vals=D[last,:,None]*(coef[x,:-1]@self.absorb)
       vals[:,-1]+=D[last]*coef[x,-1]
       D[m]=self.to_rows(vals)
    return D

def test(g, idx):
    n=g.n
    b=(np.arange(g.N)[:,None]>>np.arange(n))&1
    t=1.e-5
    s=1/(1+g.c)
    green=np.linalg.inv(np.eye(n)-g.P)
    r=np.zeros((n,2));r[idx%n,(idx//n)%2]=1.
    if idx%3==0:r=np.random.uniform(0,1,(n,2))
    w=r[:,0]*(1-s)+r[:,1]*s
    q=green@np.random.uniform(0,1,n)
    f=b@q
    def eval_r(r):
       return (Weighted(g,r,t).pi-Weighted(g,r,-t).pi)/(2*t)
    nu=eval_r(r)
    assert np.min(g.qs(nu))>-1.e-6
    hi=Weighted(g,r,t)
    lo=Weighted(g,r,-t)
    p=green@w
    cap=(p-np.diag(green)*w)*q*s*(1-s)
    def drive(v):
       return np.array([(g.apply(v,i)-v)@f for i in range(n)])
    v=nu.copy()
    d=drive(v)
    u1=g.pi.copy()
    u2=g.pi.copy()
    mass=0.
    for j in list(np.random.permutation(n))+[idx%n]:
        j=int(j)
        a=(np.eye(n)-g.P)@d
        assert min(np.min(a),np.min(cap-a))>-1.e-5
        v=g.apply(v,j)
        d2=drive(v)
        assert np.min(d-d2)>-1.e-5
        d=d2
        u1=hi.apply(u1,j); u2=lo.apply(u2,j)
        mass+=p[j]
        assert np.max(np.abs((u1-u2)/(2*t)-(nu-v+mass*g.pi)))<2.e-5
    r=np.zeros((n,2));i=idx%n
    r[i]=[s[i],-(1-s[i])]
    assert np.max(abs(eval_r(r)-sigma(g,[i])))<1.e-6

if __name__=="__main__":
 np.random.seed(87654)
 for n in range(2,7):
    for idx in range(60):
       if idx%5==0:g=line(n,np.exp(np.random.uniform(-1,1,n)))
       else:
         g=rand(n,np.exp(np.random.uniform(-1,1,n)),idx%2==0)
         g=Graph(g.P*.94,g.c)
       test(g,idx)
    print('passed 60 graphs, n =',n,flush=True)
