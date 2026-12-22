from splitref import *
fs=[np.ones(1)]
for n in range(1,12):
 q=law(n)/(n+1)
 fs.append(ref(n))
 qt=np.array([np.kron(fs[n-j],rev(fs[j]))for j in range(n+1)])
 m=qt.mean(0)
 l=m/q
 print('n',n,'bad',sum((np.diff(l.reshape(-1,2,2**i),axis=1)<-1e-7).sum() for i in range(n)), 'min',min(np.diff(l.reshape(-1,2,2**i),axis=1).min() for i in range(n)), 'Lmax',l.max(), 'L2',q@(l*l),flush=True)
