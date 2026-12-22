from pairgrad import *
def compare(P):
 n=len(P)
 F=mom(P)
 ans=[]
 for z in range(n):
    I=np.delete(np.arange(n),z)
    Q=P[I][:,I]+P[I,z,None]*P[z,I]/(1-P[z,z])
    A=mom(Q)
    B=F[I][:,I]
    C=B-A;C=C*np.eye(len(C))
    if C.min()<0:
        a,b=np.unravel_index(C.argmin(),C.shape)
        ans.append((C[a,b],I[a],I[b],z,A[a,b],B[a,b]))
 return min(ans or [(0,)])
if __name__=='__main__':
 np.random.seed(887)
 for ty in ['grid','path','symmetric','reversible','directed']:
    for n in range(3,8):
        best=(0,);arg=None
        for i in range(8 if ty=='grid' else 80):
            if ty=='grid':P=kernel([n])*(.991-i*.05)
            elif ty=='path':P=sym(n,2.,path=True)
            elif ty=='symmetric':P=sym(n,2.,path=False)
            else:P=ex(ty,n-1)
            P*=.94
            try:R=compare(P)
            except (ValueError,np.linalg.LinAlgError):continue
            if R<best:best=R;arg=P.copy()
        print(ty,n,best,flush=True)
        if best[0]<-1.e-6:print(arg.tolist(),flush=True)
