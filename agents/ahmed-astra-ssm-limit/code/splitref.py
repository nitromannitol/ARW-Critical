from intflow import *
from avgflow import pad
def ref(n):
 P=kernel([n]);P[0,0]+=.5
 X,p=stat(P);return p[np.argsort(X@(2**np.arange(n)))]
def rev(p):
 n=int(np.log2(len(p)))
 if n==0:return p
 return p.reshape([2]*n).transpose().flatten()
def stat1(h,n):
 return h@np.array(list(itertools.product([0,1],repeat=n)))[:,::-1]
if __name__=='__main__':
 fs=[np.ones(1)]
 for n in range(1,12):
    q=law(n)/(n+1)
    fs.append(ref(n))
    qt=np.array([np.kron(fs[n-j],rev(fs[j]))for j in range(n+1)])
    m=qt.mean(0)
    print('n',n,'diff',np.round(stat1(m-q,n),5),'TV',np.maximum(q-m,0).sum(),'fail',flow(q-m),flush=True)
    if n<2:continue
    L=fs[n-1]
    for j,D in enumerate((L-pad(fs[n],1,0),L-pad(fs[n],0,1),q-fs[n],q-qt[n//2])):
        print(' test',j,'mass',max(abs(D)),'mean',np.round(stat1(D,int(np.log2(len(D)))),5),'fail',flow(D),flush=True)
