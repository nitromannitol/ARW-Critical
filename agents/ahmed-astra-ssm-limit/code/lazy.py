from trace_screen import *
def transform(P,alpha=.5,M=160,r=.9):
 n=len(P); S=seq(n);y=1-2*S
 T=np.arange(n)
 def one(z):
    K=z*alpha/(1-z*(1-alpha))*P
    v=np.linalg.solve(np.eye(n)-y[:,:,None]*K,y*(1-K.sum(1)))
    F=np.prod(np.where(S[None,:,:],v[:,None,:],1.),axis=-1)
    p=np.linalg.solve(F,np.eye(1,len(S))[0])
    g=np.linalg.inv(np.eye(n)-K)
    A=np.diag(g); B=p@S
    return np.r_[B,1-2*B/A,A-2*B,p[-1],(S.T*p)@S[:,n//2]]
 Z=r*np.exp(2j*np.pi*(np.arange(M)+0.374)/M)
 X=np.array([one(z) for z in Z])
 c=np.fft.fft(X,axis=0)/M/Z[0]**np.arange(M)[:,None]
 return c.real,c.imag
if __name__=='__main__':
 for box in [[n]for n in range(2,10)]+[[2,3],[2,4],[2,2,2],[3,3]]:
    B=kernel(box);n=len(B)
    for a in (.5,.2):
        c,e=transform(B,a)
        f=c[1:90]
        def stats(m):
            i=np.unravel_index(m.argmin(),m.shape)
            return (round(m[i],8),i[0]+1,i[1])
        print(box,a,round(abs(e[:90]).max(),9),*[stats(f[:,j*n:(j+1)*n])for j in range(3)],stats(f[:,3*n:]),flush=True)
