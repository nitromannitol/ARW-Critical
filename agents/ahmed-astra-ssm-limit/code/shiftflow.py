from intflow import *
def pad(q,l,r):
 return q.reshape(2**r,-1,2**l).sum((0,2))
ns=[np.ones(1)]
for n in range(1,12):
 ns.append(law(n)/(n+1))
 if n<3:continue
 for l,r in ((1,1),(1,2),(1,4),(1,6)):
    if l+r>=n:continue
    D=ns[n-l-r]-pad(ns[n],l,r)
    print(n,l,r,D[D>0].sum(),flow(D),flush=True)
