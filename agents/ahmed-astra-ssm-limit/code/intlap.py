from cov import *
def moments(n):
 X,p=stat(kernel([n]))
 l=2**n-1
 t=2**np.arange(n)
 q=np.zeros(l+1)
 q[((1-X)@t).astype(int)]=p
 for i in range(n):
    a=q.reshape(-1,2,2**i)
    a[:,0]+=a[:,1]
 return (n+1)*q
ns=[np.ones(1)]
for n in range(1,12):
 ns.append(moments(n))
 if n<3:continue
 for k in range(1,5):
    w=np.array([sum(2**j for j in b) for b in itertools.combinations(range(n-2),k)],int)
    if len(w)==0:break
    D=ns[n][w]-2*ns[n-1][w]+ns[n-2][w]
    E=ns[n][2*w]-ns[n-1][2*w]-ns[n-1][w]+ns[n-2][w]
    F=D+E
    print(n,k,'L',D.min(),D.max(),bin(w[D.argmin()]),'mixed',E.min(),E.max(),'F',F.min(),F.max(),flush=True)
 print('single',n,ns[n][2**np.arange(n)]/(n+1),flush=True)
