from cov import *
def alltails(n):
 X,p=stat(kernel([n]))
 t=2**np.arange(n)
 q=np.zeros((2**n,n+1))
 q[(X@t).astype(int),0]=p
 for i in range(n):
    a=q.reshape(-1,2,2**i,n+1)
    old=a[:,1].copy()
    a[:,1]=a[:,0]
    a[:,1,:,1:]+=old[:,:,:-1]
    a[:,0]+=old
 return (n+1)*q[:,::-1].cumsum(axis=1)[:,::-1]
ns=[np.ones((1,1))]
for n in range(1,12):
 ns.append(alltails(n))
 if n<3:continue
 D=ns[n][:2**(n-2),1:n-1]-2*ns[n-1][:2**(n-2),1:n-1]+ns[n-2][:,1:n-1]
 for k in range(1,n-1):
    w=np.array([sum(2**j for j in b) for b in itertools.combinations(range(n-2),k)],int)
    z=D[w,:k]
    w1,h=np.unravel_index(z.argmax(),z.shape)
    print(n,k,'L',z.min(),z.max(),bin(w[w1]),h+1,flush=True)
