exec(open('work/fixedcov.py').read().split('np.random.seed')[0])
np.random.seed(939)
for n in [5,6,7,8,9]:
 for trial in range(600):
    m=20;l=-1
    u=2000; H,S=pattern(n)
    # cumulative right
    B=np.random.binomial(2,.5,size=(u,n,m));Q=np.concatenate([np.zeros((u,n,1),dtype=int),np.cumsum(B,axis=2)],axis=2)
    q=np.full((u,n),m);q[:,1:-1]=m
    def upd(Q,q,H):
        while True:
            d=Q[np.arange(len(q))[:,None],np.arange(n),q]
            C=np.zeros_like(q)
            C[:,1:]+=d[:,:-1];C[:,:-1]+=2*q[:,1:]-d[:,1:]
            z=np.minimum(q,(C+H)//2)
            if np.array_equal(z,q):return q
            q=z
    keep=np.flatnonzero((upd(Q,q,1).max(1)<m)&(upd(Q,q,0).max(1)==0))
    if not len(keep):continue
    U=upd(Q[keep].repeat(len(H),axis=0),q[keep].repeat(len(H),axis=0),np.tile(H,(len(keep),1)))
    E=(U.max(1)==0).reshape(len(keep),-1)
    C=(E*S)@H*E.sum(1)[:,None]-(E@H)*(E@S)[:,None]
    if C.min()<0:
        a,b=np.unravel_index(C.argmin(),C.shape)
        print('fail',n,trial,C[a,b],b,np.flatnonzero(E[a]).tolist(),B[keep[a]].tolist(),flush=True)
        break
 else:print('pass',n,flush=True);continue
 break
