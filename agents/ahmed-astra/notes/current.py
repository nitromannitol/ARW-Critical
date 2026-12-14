from exact import *
from collections import defaultdict
def current(n,s=0.5,T=3):
    p=np.loadtxt(f'data/law_{n}_{s}.txt')
    rows=[defaultdict(float) for _ in p]
    start={}
    for i in range(len(p)):
        if i&1:
            if n>1:
                start[(i,2 if i&2 else 0,0)]=0
        else:
            start[(i+1,1,0)]=0
    # stationary queue data via direct states with extra labelled walk
    def trans(o,a):
        if a==-1:
            k=1
            mask=1
            while True:
                yield (o,mask),1/(k*(k+1)),1
                if k>=n or (o>>k)&1==0:
                    z=(1<<k) if k<n else 0
                    yield (o|z,mask|z),1/(k+1),0
                    break
                mask|=1<<k
                k+=1
            return
        x=(a&-a).bit_length()-1
        yield (o,a^(1<<x)),s,0
        for d in (-1,1):
            mask=a; k=1
            while True:
                y=x+k*d
                if y<0 or y>=n or (o>>y)&1==0:
                    z=(1<<y) if 0<=y<n else 0
                    yield ((o^(1<<x))|z,(mask^(1<<x))|z),(1-s)/(2*k),int(y<0)
                    break
                mask|=1<<y
                yield (o,mask),(1-s)/(2*k*(k+1)),0
                k+=1
    for i in range(len(p)):
        q={(i,-1,0):1.} if i&1 else {(i+1,1,0):1.}
        while sum(q.values())>1e-15:
            r=defaultdict(float)
            for (o,a,l),w in q.items():
                for (o2,a2),v,z in trans(o,a):
                    if a2==0:rows[i][o2,l+z]+=w*v
                    else:r[o2,a2,l+z]+=w*v
            q=r
    d={():p}
    for j in range(T):
        e={}
        for seq,p0 in d.items():
            for i,x in enumerate(p0):
                if x>0:
                    for (y,l),w in rows[i].items():
                        key=(l,)+seq
                        if key not in e:e[key]=np.zeros_like(p0)
                        e[key][y]+=w*x
        d=e
        assert np.allclose(sum(d.values()),p)
    return {tuple(np.cumsum(k)):x for k,x in d.items()}
def MTP(d):
    mn=1,None
    for k,u in d.items():
        for i,j in it.combinations(range(len(k)),2):
            ki=tuple(x+(i==a) for a,x in enumerate(k))
            kj=tuple(x+(j==a) for a,x in enumerate(k))
            kij=tuple(x+(i==a)+(j==a) for a,x in enumerate(k))
            v=d.get(ki,0)*d.get(kj,0)
            if v>1e-26:
                ratio=d.get(kij,0)*u/v
                if ratio<mn[0]:mn=ratio,(k,i,j)
    return mn
if __name__=='__main__':
 for n in range(1,5):
    for T in [2,3,4]:
        d=current(n,.5,T)
        q={k:v.sum() for k,v in d.items()}
        print(n,T,len(q),sum(k[0]*v for k,v in q.items()),MTP(q),min(MTP({k:x[i] for k,x in d.items()})[0] for i in range(1<<n)))
