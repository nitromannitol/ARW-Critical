from share import *
from functools import lru_cache
@lru_cache(None)
def pattern(n):
 H=np.array(list(itertools.product(range(2),repeat=n)))
 return H,H.sum(1)
def signed(D):
 n=int(np.log2(len(D)))
 H,S=pattern(n)
 m=D.sum()
 sc=((D*S)@H)*m-(D@H)*(D@S)
 return sc.min(),sc.argmin()
np.random.seed(7632)
for n in [4,5,6,7,8,9,10,11]:
 for t in range(4000):
    L,_,_=random(n,np.random.randint(1,7),True)
    E=isgood(L,L*0)
    if E[0] and E.sum()>6:
        w=signed(E)
        if w[0]<0:
            D=pattern(n)[0][E]
            print('fail',n,t,w,np.diff(L,axis=1).tolist(),D.tolist(),flush=True);break
 else:print('pass',n,flush=True)
