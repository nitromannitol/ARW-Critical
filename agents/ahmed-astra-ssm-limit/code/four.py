from monge import *
for n in range(4,12):
 p=sorted_stat(kernel([n]))[::-1]
 best=np.zeros((2,4));example=[]
 for k in range(4,n+1):
    s,i,y=indices(n,k)
    a,b,c,d=np.array(list(itertools.combinations(range(k),4))).T
    u=p[y[:,a,b]]*p[y[:,c,d]]
    v=p[y[:,a,c]]*p[y[:,b,d]]
    w=p[y[:,a,d]]*p[y[:,b,c]]
    P=np.stack([u/v,w/v,v/(u+w),v/(u**.5+w**.5)**2],axis=-1)
    best[0]=np.maximum(best[0],P.max(axis=(0,1)))
    if k==n:best[1]=P.max(axis=(0,1))
 print(n,best,flush=True)
