from exact import *
def check(p,sz=2000):
    n=len(p).bit_length()-1
    result=[None,None]
    def compute(i,j):
        idx=np.arange(len(p))
        idx=idx[idx&(i|j)==0]
        return np.stack((p[idx],p[idx+i],p[idx+j],p[idx+i+j]),axis=1)
    for i,j in it.combinations([1<<i for i in range(n)],2):
        q=compute(i,j)
        z=np.tan(np.random.rand(sz,n-2)*np.pi)
        z[sz//2:]=np.abs(z[sz//2:])
        z[-1:]=1
        def test(z):
            a=np.ones((len(z),1))
            for col in z.T:a=np.column_stack((a,a*col[:,None]))
            b=a@q; v=b[:,1]*b[:,2]-b[:,0]*b[:,3]
            v/=abs(b).max(axis=1)**2
            return v
        v=test(z)
        for m in [0,1]:
            k=v[m*sz//2:].argmin()+m*sz//2
            if result[m]==None or v[k]<result[m][0]:result[m]=[float(v[k]),i,j,z[k]]
    return result
if __name__=='__main__':
    for s in [0.5,0.05,0.95]:
        for n in range(3,10):
            p=np.loadtxt(f'notes/data/law_{n}_{s}.txt')
            roots=np.roots(np.bincount([i.bit_count() for i in range(len(p))],weights=p)[::-1])
            w=check(p)
            print(n,s,max(abs(roots.imag)),w[0][:3],w[1][:3])
