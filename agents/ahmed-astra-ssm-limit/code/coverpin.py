from intflow import *
def cover(p):
 p=np.array(p)
 p=p.reshape(2,-1)
 p/=p.sum(1)[:,None]
 m=p.shape[1]
 g=nx.DiGraph()
 for i in range(m):
    g.add_edge(-1,i,capacity=p[0,i])
    g.add_edge(i+m,-2,capacity=p[1,i])
    g.add_edge(i,i+m,capacity=2.)
    k=1
    while k<m:
        g.add_edge(i,(i^k)+m,capacity=2.)
        k*=2
 v,(s,t)=nx.minimum_cut(g,-1,-2)
 s1=[i for i in s if 0<=i<m];s2=[i-m for i in s if m<=i]
 return p[0,s1].sum()-p[1,s2].sum(),s1[:5]
def prefix(n,perm=None):
 p=law(n).reshape([2]*n)
 if perm is not None:p=p.transpose(perm)
 w=(-2.,None)
 for i in range(n-1):
    for j,d in enumerate(p.reshape(2**i,-1)):
       t,s=cover(d)
       if t>w[0]:w=(t,(i,j,s))
 print(n,perm,w,flush=True)
if __name__=='__main__':
 for n in range(2,12):
    prefix(n)
    prefix(n,list(range(0,n,2))+list(range(1,n,2)))
