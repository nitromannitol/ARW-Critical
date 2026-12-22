import itertools,numpy as np, scipy.sparse as sp, scipy.sparse.linalg as la
import sys
def trunc(k):
    n=2*k
    D=[]
    for z in itertools.product(range(3),repeat=k):
         A=tuple(itertools.accumulate(z))
         B=tuple(2*j+2-x for j,x in enumerate(A))
         D.append((A,B,(.25**k)*2**z.count(1)))
    I={(0,)*n:0}
    seq=list(I)
    a=[];b=[];c=[];hlist=[]
    for i,y in enumerate(seq):
      Y=(0,)+y
      for A,B,w in D:
          for h in (0,1):
              Z=[0]*(n+1)
              for j,t in enumerate(A):
                  d=2*j+2-h-Y[t]
                  if d<=0:break
                  if d<=n:Z[d]=B[j]
              else:
                  for j in range(1,n+1):Z[j]=max(Z[j],Z[j-1])
                  z=tuple(Z[1:])
                  if z not in I:
                      I[z]=len(I)
                      seq.append(z)
                  a.append(i);b.append(I[z]);c.append(w);hlist.append(h)
    N=len(I)
    ij=(a,b)
    T=[sp.coo_matrix((np.array(c)*(np.array(hlist)==h),ij),shape=(N,N)).tocsr() for h in [0,1]]
    return T
def diag(k):
    T=trunc(k)
    A=T[0]+T[1]
    N=A.shape[0]
    def ev(A):
        if N<20:
            e,V=np.linalg.eig(A.toarray())
        else:
            e,V=la.eigs(A,k=6,which='LM',tol=1e-11)
        p=np.argsort(-abs(e))
        return e[p],V[:,p[0]].real
    e,v=ev(A)
    _,u=ev(A.T)
    u=u/(u@v)
    x=e[0].real
    gap=1-abs(e[1])/x
    B=T[1]@T[0]@T[1]@T[1]
    C=B-T[1]@T[1]@T[0]@T[1]
    print(k,N, 'pressure',round(np.log(x),7),'gap',round(gap,7),'holes',round(u@(T[1]@v)/x,7), '0100',round(u@(B@v)/x**4,8), 'asym',round(u@(C@v)/x**4,10),e[:4].round(5))
if __name__=='__main__':
    for k in map(int,sys.argv[1:]): diag(k)
