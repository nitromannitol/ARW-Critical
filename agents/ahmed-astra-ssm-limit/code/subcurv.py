from linejoint import *
import linejoint,functools
linejoint.exitmatrix=functools.lru_cache(None)(exitmatrix)
def vals(n,L,K):
    ind,p=list(tests(n,L,K,upper=True,backward=True))[-1]
    # P(Y(i)<=d_i)=p. expectation sup Y(i)-d_i 
    D=dict(zip(ind,p))
    result=[]
    for t in ind:
        result.append(sum(1-D.get(tuple(min(K,j+i)for j in t),0) for i in range(K)))
    return ind,np.array(result)
L,K=6,12
rows=[np.zeros(len(list(itertools.combinations_with_replacement(range(K+1),L))))]
for n in range(1,7):
    t,a=vals(n,L,K)
    rows.append(a*(n+1))
    if n>1:
        d=rows[-1]-2*rows[-2]+rows[-3]
        ix=dict(zip(t,range(len(t))))
        bad=[]
        for i,r in enumerate(t):
            if any(v<2*(j//2+1)for j,v in enumerate(r)):continue
            for j,h in enumerate(r):
                if h>1 and (j==0 or h>r[j-1]):
                    b=ix[r[:j]+(h-1,)+r[j+1:]]
                    if d[i]>d[b]+1e-10:bad.append((d[b]-d[i],r,j))
        print(n,len(bad),min(bad) if bad else '-',min(bad,key=lambda x: (x[1][x[2]],x[2])) if bad else '-',flush=True)
