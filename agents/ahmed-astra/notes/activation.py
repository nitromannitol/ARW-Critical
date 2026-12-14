from finite import *
def testmix(g):
    n=g.n
    mask=np.arange(g.N)
    S=((mask[:,None]&mask[None,:])==mask).astype(float)
    vals={}
    W=[];U=[];V=[]
    for T in range(g.N):
        w=g.D[0].copy()
        for i in range(n):
            if T>>i&1:w=g.c[i]*(g.add(w,i)-g.add(w,np.r_[g.P[i],g.exit[i]]))@g.D
        active=np.where(mask&T==0)[0]
        F=(T>>np.arange(n)&1)==0
        b=np.linalg.solve(np.eye(n)-g.P*F[:,None],g.exit*F)
        for X in active:
            z=w.copy()
            for j in range(n):
                if X>>j&1:z=g.add(z,j)@g.D
            v=z@g.K@S;vals[T,X]=v
            for i in range(n):
                if X>>i&1:
                    U.append(((v-vals[T,X^1<<i]).min(),T,X,i,(v-vals[T,X^1<<i]).argmin()))
                    V.append(((v-b[i]*vals[T,X^1<<i]).min(),T,X,i,(v-b[i]*vals[T,X^1<<i]).argmin()))
                    if X|T==g.N-1:W.append((v.min(),T,X,i))
    return min(U),min(V),min(W)

if __name__=="__main__":
    for n in range(2,6):print(n,testmix(line(n)))

