from fast_return import *
def exitmatrix(n,hold=0):
 P=kernel([n])
 P[0,0]+=hold
 X,p=stat(P)
 pi=p[np.argsort(X@(2**np.arange(n)[::-1]))]
 m=n+2
 z=np.exp(2j*np.pi*(np.arange(m)+.412)/m)
 S=seq(n)
 parity=S@2**np.arange(n)[::-1]
 J=[np.flatnonzero(1-row) for row in S.T]
 I=np.eye(2**n)
 res=[]
 for h in z:
    A=np.array([I[:,np.bitwise_xor(parity,2**(n-1-j))] for j in range(n)],dtype=complex)
    for u in range(3000):
        old=A.copy()
        for j in range(n):
            B=(P[j]@A.reshape(n,-1)).reshape(I.shape)+I*(1-P[j].sum()+(h-1)*.5*(j==n-1))
            A[j][:,S[:,j]>0]=B@B[:,J[j]]
        if np.max(abs(A-old))<5.e-15:break
    res.append(A[-1].T)
 a=np.fft.fft(res,axis=0)/m/z[0]**np.arange(m)[:,None,None]
 assert np.max(abs(a.imag))<1.e-11 and np.min(a.real)>-1.e-11
 a=np.maximum(a.real,0)
 assert np.max(abs(pi@a.sum(0)-pi))<1.e-10
 return pi,a
def tests(n,L,K,hold=0,upper=True,backward=False):
    pi,A=exitmatrix(n,hold)
    if backward:A=A.transpose((0,2,1))*pi[None,None,:]/pi[None,:,None]
    a=np.ones((1,len(pi)))
    for l in range(1,L+1):
        keys=list(itertools.combinations_with_replacement(range(K+1),l))
        out=np.zeros((len(keys),len(pi)))
        if l==1:
            b=A.sum(2).cumsum(0)
            if upper:out[:]=b[np.minimum(np.arange(K+1),n+1)]
            else:
                out[0]=1
                out[1:]=1-b[np.minimum(np.arange(K),n+1)]
        else:
            for j,B in enumerate(A):
                if upper:
                    ii=ix[(0,)*(l-1)] if False else 0
                    size=len(a)
                    ids=[]
                    for v in range(K-j+1):
                        i0=ix[(v,)*(l-1)]
                        i1=ix[(v,)+(K-j,)*(l-2)]
                        for h in range(i0,i1+1):
                            if prev[h][-1]<=K-j:ids.append(h)
                    pp=a@B.T
                    cnt=0
                    for v in range(K-j+1):
                        t=ix2[(v+j,)*l]
                        k0=sum(1 for h in ids if prev[h][0]>=v)
                        out[t:t+k0]+=pp[ids[len(ids)-k0:]]
                else:
                    ii=[idx for idx,key in enumerate(keys) if key[0]<=j]
                    jj=[ix[tuple(max(z-j,0) for z in keys[idx][1:])] for idx in ii]
                    out[ii]+=a[jj]@B.T
        ix={x:i for i,x in enumerate(keys)}
        prev=keys
        yield keys,out@pi
        a=out
        if l<L:
            ix2={x:i for i,x in enumerate(itertools.combinations_with_replacement(range(K+1),l+1))}
if __name__=='__main__':
 for upper in (True,False):
  for backward in (False,True):
    for n in range(1,8):
        L,K=(7,11) if n<5 else (5,10)
        worst=0
        for (keys,p),(_,q) in zip(tests(n,L,K,upper=upper,backward=backward),tests(n+1,L,K,upper=upper,backward=backward)):
            d=(q-p)*(2*upper-1)
            if np.max(d)>worst+1.e-8:
                worst=d.max();i=d.argmax()
                print('bad',n,upper,backward,worst,keys[i],p[i],q[i],flush=True)
        print('done',upper,backward,n,worst,flush=True)
