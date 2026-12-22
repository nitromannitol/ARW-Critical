from share import *
def test(h,W):
 n=len(W)
 I=np.where(h==0)[0]
 F=np.eye(n,dtype=int)[I]
 D=h+F[:,None,:]+F[None,:,:]
 D[np.arange(len(I)),np.arange(len(I))]-=F
 H=np.r_[h[None],D.reshape(-1,n)]
 q=np.full_like(H,W.shape[1]-1)
 while True:
    C=(W[np.arange(n),q]).sum(axis=1)
    y=np.minimum(q,(C+H)//2)
    if np.array_equal(q,y):break
    q=y
 good=q.sum(1)==0
 if not good[0]:return
 G=good[1:].reshape(len(I),len(I))
 E=np.where(np.diag(G))[0]
 return I[E],1-G[np.ix_(E,E)].astype(int)
def run(n,m,samples=10000):
 np.random.seed(123)
 types=set();good=0
 for _ in range(samples):
    W=random(n,m,True)[0]
    h=(np.random.rand(n)<.08).astype(int)
    z=test(h,W)
    if z is None: continue
    good+=1
    I,C=z
    for i,j,k in itertools.combinations(range(len(I)),3):
        typ=(C[i,j],C[i,k],C[j,k])
        if typ not in types:
            types.add(typ)
            print('type',typ,h,I,[i,j,k],C.tolist(),flush=True)
            if len(types)==8:return
 print('good',good)
if __name__=='__main__':
 run(6,12,4000)
