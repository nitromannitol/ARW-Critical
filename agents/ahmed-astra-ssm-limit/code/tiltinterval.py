exec(open('work/tiltpair.py').read().split('np.random.seed(8564)')[0])
for n in range(3,12):
 p=sorted_stat(intflow.kernel([n]))
 best=1.
 info=[]
 for d in range(3,n+1):
    J=testind(n,d)
    z=p[J]*p[J[:,::-1]]
    z/=z.sum(1,keepdims=True)
    v=z*(seq(d).sum(1)-d/2)
    w=v@seq(d)
    if w.min()<best:
        a,b=np.unravel_index(w.argmin(),w.shape)
        best=w.min()
        info=[d,b,J[a,0],J[a,-1]]
 print(n,best,info,flush=True)
