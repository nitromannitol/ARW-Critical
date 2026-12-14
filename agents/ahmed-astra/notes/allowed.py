import numpy as np
from itertools import *
def allowed(n,maxnum=150,jumps=False,rng=None):
    if rng is None:rng=np.random.default_rng()
    marks=rng.integers(2,size=(maxnum+2,n))
    left=np.vstack((np.zeros(n,dtype=int),np.cumsum(rng.integers(2,size=(maxnum+3,n)),axis=0)))
    masks=np.arange(1<<n)
    u=masks[:,None]>>np.arange(n)&1
    live=np.ones(len(u),bool)
    if jumps:live &= ((marks[1]+u)<=1).all(axis=1)
    a=np.full_like(u,maxnum)
    ix=np.arange(n)
    for loop in range(maxnum*n+1):
        if jumps:J=a
        else:J=np.where(a>0,a+marks[a,ix]+u-1,0)
        L=left[J,ix];R=J-L
        K=np.pad(R[:,:-1],((0,0),(1,0)))+np.pad(L[:,1:],((0,0),(0,1)))
        if jumps: K=K.clip(0,maxnum)+u-1+marks[K.clip(0,maxnum)+u,ix]
        z=np.minimum(a,K.clip(0))
        if np.array_equal(z,a):break
        a=z
    return list(map(int,np.where(live & (a==0).all(axis=1))[0]))
def test(n,q):
    if not q:return []
    H={i:np.cumsum([0]+[(i>>j)&1 for j in range(n)]) for i in range(1<<n)}
    out=set()
    for i,j in combinations(q,2):
        if i.bit_count()<j.bit_count():i,j=j,i
        if i.bit_count()>j.bit_count() and not any(j|1<<a in q for a in range(n) if (i&~j)>>a&1):
            out.add('matroid')
        for k in [-1,0,1]:
            m=H[i];z=H[j]+k
            for v in [np.minimum(m,z),np.maximum(m,z)]:
                if int(np.diff(v)@(1<<np.arange(n))) not in q:out.add('interval')
    return out
if __name__=='__main__':
 rng=np.random.default_rng(11)
 for jumps in [True]:
    for n in range(3,7):
        a=b=c=0
        for z in range(250):
            q=allowed(n,maxnum=4*n*n,jumps=jumps,rng=rng)
            if q:
                a+=1
                defects=test(n,q)
                if 'matroid' in defects:b+=1
                if 'interval' in defects:
                    if not c:print('example',n,[f'{i:0{n}b}' for i in q])
                    c+=1
        print(n,jumps,a,b,c,flush=True)
