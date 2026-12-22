from linejoint import *
def laws(n,l,B=2):
    pi,A=exitmatrix(n)
    group=np.zeros((B+1,len(pi),len(pi)))
    for i,a in enumerate(A):group[min(i,B)]+=a
    P=pi[None,:]
    for j in range(l):
        P=np.stack([P@a for a in group],axis=1).reshape(-1,len(pi))
        f=P.sum(1).reshape([B+1]*(j+1))
        u=f;v=f
        for s in range(j+1):
            u=u.cumsum(axis=s)
            v=np.flip(np.flip(v,axis=s).cumsum(axis=s),axis=s)
        yield u,v
for n in range(1,8):
    for j,((u,v),(w,z)) in enumerate(zip(laws(n,7,3),laws(n+1,7,3))):
        d=w-u;g=v-z
        if d.max()>1.e-9 or g.max()>1.e-9:
            print(n,j+1,d.max(),np.unravel_index(d.argmax(),d.shape),g.max(),np.unravel_index(g.argmax(),g.shape),flush=True)
            break
    else: print('pass',n,flush=True)
