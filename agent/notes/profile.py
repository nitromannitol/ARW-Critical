from exact import *
def path_test(p):
    n=len(p).bit_length()-1
    ms=[]
    for i,j in it.combinations(range(n),2):
        if j-i<2: continue
        bit=1<<i; b=1<<j
        z=np.arange(len(p))
        z=z[(z&((bit|b)*3))==0]
        x=2*bit; y=2*b if j<n-1 else 0
        ratios=p[z+bit+b]*p[z+x+y]/(p[z+x+b]*p[z+bit+y])
        a=ratios.argmin()
        ms.append((float(ratios[a]),i,j,bin(z[a])))
    return min(ms,default=(1,))
for s in [0.5,0.05,0.95]:
 for n in range(3,10):
    p=np.loadtxt(f'data/law_{n}_{s}.txt')
    q=np.loadtxt(f'data/law_{n-1}_{s}.txt')
    v=p.reshape(2,-1).sum(axis=0)/q; w=p.reshape(-1,2).sum(axis=1)/q
    def min_gradient(v):
        s=[]
        for i in range(n-2):
            a=v.reshape(-1,4,1<<i)
            s.append((a[:,1,:]-a[:,2,:]).min())
        return float(min(s))
    print(n,s,path_test(p),min_gradient(v),min_gradient(w))
