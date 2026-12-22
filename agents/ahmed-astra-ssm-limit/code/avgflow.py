from intflow import *
def pad(q,l,r):
 return q.reshape(2**r,-1,2**l).sum((0,2))
if __name__=='__main__':
 ns=[np.ones(1)]
 for n in range(1,12):
    ns.append(law(n)/(n+1))
    if n<2:continue
    D=ns[n-1]-(pad(ns[n],0,1)+pad(ns[n],1,0))/2
    print(n,D[D>0].sum(),flow(D),flush=True)
