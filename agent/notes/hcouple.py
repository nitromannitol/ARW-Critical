from exact import *
from collections import defaultdict
def kernels(n,s=0.5):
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

    f=[defaultdict(float) for _ in p]
    r=[defaultdict(float) for _ in p]
    H=[np.r_[0,np.cumsum([(i>>j)&1 for j in range(n)])] for i in range(len(p))]
    for i,q in enumerate(rows):
        for (j,l),w in q.items():
            f[i][tuple(H[j]+l)]+=w
            r[j][tuple(H[i]-l)]+=w*p[i]/p[j]
    return H,f,r

def gradient(H):
    n=len(H[0])-1
    for i in range(1<<n):
        for j in range(n+1):
            if j>0 and i>>(j-1)&1:continue
            if j<n and not i>>j&1:continue
            k=i^(1<<j if j<n else 0)^(1<<(j-1) if j>0 else 0)
            yield i,k,j

def gradient_test(H,f,allsets=False):
    from curtest import upper
    n=len(H[0])-1
    A=[]
    for i,j,b in gradient(H):
        h=f[i].copy()
        for k,x in f[j].items():h[tuple(y+(b==0) for y in k)]-=x
        for a in range(n+1):
            v=defaultdict(float)
            for k,x in h.items():v[k[a]]+=x
            z,w=0,-100.
            for c in sorted(v,reverse=True):
                z+=v[c];w=max(w,z)
            A.append((w,i,j,b,a))
        if allsets:
            h={k:x for k,x in h.items()}
            h.update({tuple(h0-l for h0 in h1):h.get(tuple(h0-l for h0 in h1),0.) for h1 in H for l in range(-n-2,n+3)})
            A.append((upper(h)[0],i,j,b,-1))
    return max(A),[max(a for a in A if a[3]==b) for b in range(n+1)]

if __name__=='__main__':
 for n in range(1,int(sys.argv[1])+1):
    H,f,r=kernels(n)
    for k in [f,r]:
        print('forward' if k is f else 'reverse',n,gradient_test(H,k,n<=4),flush=True)
