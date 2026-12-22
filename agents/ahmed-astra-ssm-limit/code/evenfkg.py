from sym import *
import itertools
def check(n,D=1):
 p=sorted_stat(kernel([n]))[::-1]
 base=np.arange(len(p))
 w=1<<(n-1-np.arange(n))
 for end in [0,1]:
    best=0;count=0
    for i,j in itertools.combinations(range(n-D+end*D),2):
        if j==i+D or (j-i)%2:continue
        ok=base.copy()
        def step(i):
            mask=w[i]
            if i+D<n:mask-=w[i+D]
            return mask
        for t in (i,j):
            ok=ok[(ok&w[t])==0]
            if t+D<n:ok=ok[(ok&w[t+D])>0]
        z=p[ok]*p[ok+step(i)+step(j)]/p[ok+step(i)]/p[ok+step(j)]
        count+=(z<1-1.e-7).sum()
        if z.min()-1<best:
            best=z.min()-1;idx=i,j,ok[z.argmin()]
    print(n,D,end,'neg',count,'min',round(best,6),idx if best else '',flush=True)
if __name__=='__main__':
 for n in range(4,12):
    for D in (1,2):check(n,D)
