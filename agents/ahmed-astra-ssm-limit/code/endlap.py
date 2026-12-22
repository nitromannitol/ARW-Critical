from linejoint import *
import linejoint
import functools
linejoint.exitmatrix=functools.lru_cache(None)(exitmatrix)
for upper in (True,False):
  for backward in (True,False):
    for n in range(2,8):
        L,K=(5,9)
        ratios=[]
        for (keys,p),(_,q),(_,r) in zip(*(tests(j,L,K,upper=upper,backward=backward) for j in (n-1,n,n+1))):
            d=(p*n-2*(n+1)*q+(n+2)*r)*(2*upper-1)
            ratios.append((d.min(), d.max(), keys[d.argmin()], keys[d.argmax()]))
        print(upper,backward,n,ratios[0],min(ratios),max(ratios,key=lambda a:a[1]),flush=True)
