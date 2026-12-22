from linejoint import *
import linejoint,functools
linejoint.exitmatrix=functools.lru_cache(None)(exitmatrix)
def vals(n,L,K,backward):
  ind,p=list(tests(n,L,K,upper=False,backward=backward))[-1]
  D={t:v for t,v in zip(ind,p)}
  return ind,np.array([sum(1-D[tuple(max(j-i,0)for j in t)] for i in range(max(t))) for t in ind])
for backward in (False,True):
 for L,K,m in ((6,11,6),(10,8,5),(4,23,6)):
    rows=[np.max(list(itertools.combinations_with_replacement(range(K+1),L)),1)]
    for n in range(1,m+1):
        ind,a=vals(n,L,K,backward)
        rows.append((n+1)*a)
        if n>=2:
            d=rows[-1]-2*rows[-2]+rows[-3]
            print(n,backward,L,K,d.min(),d.max(),ind[d.argmin()],ind[d.argmax()],flush=True)
