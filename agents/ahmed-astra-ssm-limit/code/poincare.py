from pos import *
import scipy.linalg as sl
def test(P):
 n=len(P);X,p,A,B,_=op(P);N=len(p)
 a=A.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
 b=B.transpose(0,2,1)*np.sqrt(p[:,None]/p[None,:])
 t=lambda M:M.transpose(0,2,1)
 c=(a+b)*.5
 h=b-a
 E=(h+t(h)).sum(0)/2
 gap=sl.eigvalsh(E)[1]
 L=E+np.sqrt(p[:,None]*p[None,:])
 d=lambda M:(t(M)@M).sum(0)
 sig=lambda F:sl.eigvalsh(F,L,eigvals=(N-1,N-1))[0]
 return [gap*np.linalg.inv(np.eye(n)-P).diagonal().max(),sig(d(h)),sig(d(c*h)),sig(d(a-np.eye(N))),sig(d(a-c@a))]
if __name__=='__main__':
 for box in [[n] for n in range(2,10)]+[[2,2],[2,3],[2,4],[2,2,2],[3,3]]:
    try:print(box,'normal',np.round(test(.9953*kernel(box)),5),flush=True)
    except ValueError:pass
