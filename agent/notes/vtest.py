from hcouple import *
from curtest import upper
def test(n):
 H,f,r=kernels(n); worst1=(-1,);worst2=(-1,)
 for j in range(n):
    for i in range(1<<n):
        if i>>j&1:continue
        q=r[i].copy()
        for k,x in r[i+(1<<j)].items():q[k]-=x
        for subset in range(1<<n):
            s=defaultdict(float)
            for k,x in q.items():s[int(np.diff(k)@[subset>>l&1 for l in range(n)]+k[0])]+=x
            z=0
            for y in sorted(s,reverse=True):
                z+=s[y]
                worst1=max(worst1,(z,i,j,subset,y))
                if subset & (subset+1)==0: worst2=max(worst2,(z,i,j,subset,y))
 print(n,worst1,worst2,flush=True)
for n in range(2,6):test(n)
