from scaleflow import *
def diff(P):
 q=proba(P)[::-1]
 p=proba(P*.99999)[::-1]
 n=len(P)
 w=q/q[0]
 w0=p/p[0]
 d=np.log(w/w0)*1e5
 print('max,min change',d.max(),d.min(),'at',bin(d.argmax()))
 def derivative(u,i):return u.reshape(-1,2,2**i)[:,1]-u.reshape(-1,2,2**i)[:,0]
 ls=np.log(w)
 k=np.array([derivative(d,i).max() for i in range(n)])
 l=np.array([derivative(derivative(ls,i),j).max() for i in range(n) for j in range(i)])
 a=np.array([derivative(derivative(ls,i),j).min() for i in range(n) for j in range(i)])
 print('single ratio maxderivs',k,'Lsubmod',l.max(),a.min(),flush=True)
if __name__=='__main__':
 for box in ([3],[4],[6],[8],[9],[10],[11],[2,3],[3,3],[2,2,2]):
    print('box',box)
    diff(kernel(box))
