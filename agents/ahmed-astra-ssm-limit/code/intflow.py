from cov import *
import networkx as nx
def law(n):
 X,p=stat(kernel([n]));t=2**np.arange(n)
 q=np.zeros(2**n);q[(X@t).astype(int)]=p
 return (n+1)*q
def flow(D):
 m=len(D)
 g=nx.DiGraph()
 cap=D[D>0].sum()+1
 for i in range(m):
    if D[i]>0:g.add_edge(-1,i,capacity=D[i])
    elif D[i]<0:g.add_edge(i,-2,capacity=-D[i])
    k=m-1-i
    while k:
        h=k & -k
        g.add_edge(i,i+h,capacity=cap)
        k-=h
 v,(s,t)=nx.minimum_cut(g,-1,-2)
 A=sorted(s-{-1})
 return sum(D[A]),[bin(j) for j in A if not any((j^2**l) in s and (j&2**l)>0 for l in range(int(np.log2(m))))][:15]
if __name__=='__main__':
 ns=[np.ones(1)]
 for n in range(1,13):
    ns.append(law(n))
    if n<3:continue
    D=ns[n].reshape(4,-1).sum(0)-2*ns[n-1].reshape(2,-1).sum(0)+ns[n-2]
    print(n,D[D>0].sum(),flow(D),flush=True)
