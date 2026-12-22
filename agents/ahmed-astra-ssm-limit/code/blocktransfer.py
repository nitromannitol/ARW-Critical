import itertools,collections, numpy as np
def data(p):
 D=collections.Counter()
 for z in itertools.combinations(range(2*p),p):
    seq=[0]*(2*p)
    for i in z: seq[i]=1
    a=[x+y for x,y in zip(seq[::2],seq[1::2])]
    A=(0,)+tuple(itertools.accumulate(a))
    B=tuple(2*i-x for i,x in enumerate(A))
    D[(A,B)] +=1
 return D
def push(p,Y,A,B,h):
 z=[0]*(p+1)
 for j in range(1,p+1):
    i=max(0,2*j-Y[A[j]]-h)
    if i==0: return None
    if i<=p: z[i]=B[j]
 for i in range(1,p+1): z[i]=max(z[i-1],z[i])
 return tuple(z)
def graph(p):
 D=data(p)
 n=sum(D.values())
 G={}
 q=[(0,)*(p+1)]
 while q:
    Y=q.pop()
    if Y in G:continue
    g=collections.Counter()
    for (A,B),w in D.items():
     for h in [0,1]:
        t=push(p,Y,A,B,h)
        if t is not None:
            g[t,h]+=w/n
    G[Y]=g
    q.extend(t for t,h in g if t not in G)
 return G
if __name__=='__main__':
 from scipy.sparse.csgraph import connected_components
 import sys
 for p in map(int,sys.argv[1:]):
    G=graph(p)
    I={y:i for i,y in enumerate(G)}
    N=len(I)
    T=np.zeros((2,N,N))
    for y,g in G.items():
        for (z,h),w in g.items():T[h,I[y],I[z]]=w
    A=T.sum(axis=0)
    r,L=connected_components(A,connection='strong')
    print('p',p,N,'scc',r)
    for i in range(r):
        l=np.where(L==i)[0]
        M=A[l,:][:,l]
        H=T[:,l,:][:,:,l]
        d,v=np.linalg.eig(M)
        if max(abs(d))<.999:continue
        w=v[:,np.argmax(d.real)].real
        d,u=np.linalg.eig(M.T)
        u=u[:,np.argmax(d.real)].real
        u=u/(w@u)
        print(len(l),max(abs(d)),list(I)[l[0]], [u@M@w for M in [H[1],H[1]@H[1],H[1]@H[0]@H[1]@H[1],H[1]@H[1]@H[0]@H[1]]])
