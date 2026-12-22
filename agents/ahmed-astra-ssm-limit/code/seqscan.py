from sequential import *
from sym import sym
def transpcov(P,i):
 n=len(P);S=np.delete(np.arange(n),i)
 T=P[np.ix_(S,S)]+np.outer(P[S,i],P[i,S])/(1-P[i,i])
 G=np.linalg.inv(np.eye(n)-P)
 M=run(T)(P[i,S]/(1-P[i,i]))
 return M/np.outer(G[i,S],G[i,S])
if __name__=='__main__':
 np.random.seed(120)
 for n in range(3,10):
    for r in [1.,.98,.7]:
        try:
            P=r*kernel([n]);A=np.array([transpcov(P,i) for i in range(n)])
            print(n,r,A.max(),np.unravel_index(A.argmax(),A.shape),flush=True)
        except (ValueError,np.linalg.LinAlgError):continue
 for path in (True,False):
    for n in (3,4,5,6):
        best=-1;diag=-1
        for _ in range(2000):
            i=np.random.randint(n)
            P=sym(n,np.random.uniform(.1,4),.2,path)
            try:C=transpcov(P,i)
            except (ValueError,np.linalg.LinAlgError):continue
            if np.min(np.linalg.inv(np.eye(n)-P)[i])<1e-5:continue
            if C.max()>best:
                if best<1.e-4 and C.max()>1.e-4:print('pos',n,i,P.tolist(),C.tolist(),flush=True)
                best=C.max()
            diag=max(diag,C.diagonal().max())
        print('best',path,n,best,'diag',diag,flush=True)
