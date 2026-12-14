from exact import *
from functools import lru_cache
def inverseKernel(n,c):
    N=2**n
    if np.isscalar(c):c=np.repeat(c,n)
    R=np.zeros((N,N))
    R[0,0]=1
    def add(s,x):
        if x<0 or x>=n:
            yield s,1.
            return
        if not s>>x&1: 
            yield s|(1<<x),1.
            return
        a=b=x
        while a>=0 and s>>a&1:a-=1
        while b<n and s>>b&1:b+=1
        yield s|(1<<a if a>=0 else 0),(b-x)/(b-a)
        yield s|(1<<b if b<n else 0),(x-a)/(b-a)
    for m in range(1,N):
        x=(m&-m).bit_length()-1
        q=m^(1<<x)
        for t in np.flatnonzero(R[q]):
            for y,h in [(x,1+c[x]),(x-1,-c[x]/2),(x+1,-c[x]/2)]:
                for u,p in add(int(t),y): R[m,u]+=R[q,t]*h*p
    return R

if __name__=="__main__":
    n=int(sys.argv[1]); R=inverseKernel(n,1)
    P=np.linalg.inv(R)
    print('Check',abs(P[-1]-np.loadtxt(f'data/law_{n}_0.5.txt')).max())
    print('min signed',min((((-1)**(s&~u).bit_count()*R[s,u]),s,u) for s,u in it.product(range(1<<n),repeat=2)))
    print('min ordered',max([(lattice_tests(p+1e-13)[0],i) for i,p in enumerate(P)]))
    for s in range(1<<n):
        print(f"{s:0{n}b}", ' '.join(f"{u:0{n}b}:{R[s,u]:.5g}" for u in np.flatnonzero(abs(R[s])>1e-10)))
