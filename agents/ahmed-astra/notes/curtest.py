from current import *
import networkx as nx
def upper(v):
    G=nx.DiGraph()
    G.add_nodes_from([-1,-2])
    for i,x in v.items():
        if x>=0:G.add_edge(-1,i,capacity=float(x))
        else:G.add_edge(i,-2,capacity=float(-x))
        for j in range(len(i)):
            k=(*i[:j],i[j]+1,*i[j+1:])
            if k in v:G.add_edge(i,k,capacity=2.)
    val,(S,T)=nx.minimum_cut(G,-1,-2)
    return sum(x for x in v.values() if x>0)-val,S-{-1}
if __name__=='__main__':
 for n in range(1,5):
    T=3
    d=current(n,.5,T)
    p=sum(d.values())
    worst=(-1,)
    worst2=(-1,)
    for i in range(1<<n):
        for j in range(n):
            if i&(1<<j):continue
            i2=i|(1<<j)
            v={k:q[i2]/p[i2]-q[i]/p[i] for k,q in d.items()}
            w=upper(v)[0]
            if w>worst[0]:worst=w,(i,i2)
        if i==0:continue
        v={k:zeta(q)[i]/zeta(p)[i]-q.sum() for k,q in d.items()}
        w=upper(v)[0]
        if w>worst2[0]:worst2=w,i
    print(n,worst,worst2)
