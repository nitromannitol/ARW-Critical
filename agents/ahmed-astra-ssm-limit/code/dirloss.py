from poincare import *
def test1(P):
 n=len(P);X,p,A,B,_=op(P);N=len(p)
 a=A.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
 b=B.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
 t=lambda M:M.transpose(0,2,1)
 c=(a+b)*.5
 h=b-a
 E=(h+t(h)).sum(0)/2
 gap=sl.eigvalsh(E)[1]
 m=np.sqrt(p[:,None]*p[None,:])
 d=np.eye(N)-t(c)@c
 L=E-t(c)@E@c
 diag=np.linalg.inv(np.eye(n)-P).diagonal().max()
 v=[sl.eigvalsh(l)[1] for l in L]
 g=[sl.eigvalsh(l,u+m+1e-8*np.eye(N),eigvals=(0,1))[1] for l,u in zip(L,d)]
 q=[sl.eigvalsh(l,E+m,eigvals=(0,1))[1] for l in L]
 s=sl.eigvalsh(L.sum(0),d.sum(0)+m,eigvals=(0,2))[1]
 return [gap*diag,min(v),min(g)*diag,min(q),s*diag]
if __name__=='__main__':
 for box in [[n] for n in range(2,10)]+[[2,2],[2,3],[2,4],[2,2,2],[3,3]]:
    try:print(box,np.round(test1(.9953*kernel(box)),7),flush=True)
    except ValueError:pass
