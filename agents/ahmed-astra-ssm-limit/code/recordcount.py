import numpy as np
def tryit(a=3,k=1):
 n=3*a+k+20
 U=np.random.randint(0,np.random.randint(1,4),2*n)
 U[n+np.random.randint(n-k-2*a):]=0
 X=np.cumsum(1-U)
 M=np.array([np.max(X[l:n:a])for l in range(a)])
 N=np.roll(M,k)+k
 score=np.zeros(a,dtype=int)
 for s in range(n,2*n):
    r=s%a
    D=max(0,X[s]-M[r]);v=max(0,N[r]-M[r])
    if v and D:
        for j in range(min(v,D)):score[D-1-j]+=1
    M[r]+=D
 if min(M-N)<0:return
 if min(score.cumsum()-k*np.arange(1,a+1))<0:
    print(a,k,X,n,N,score);exit()
if __name__=='__main__':
 np.random.seed(195)
 for a in range(3,9):
    for i in range(4000):tryit(a,np.random.randint(1,a*2))
    print('pass',a,flush=True)
