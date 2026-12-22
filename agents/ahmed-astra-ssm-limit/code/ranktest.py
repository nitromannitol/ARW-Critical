from intflow import *
def checks(P,show=True):
 n=len(P)
 X,p=stat(P)
 p=p[np.argsort(X@2**np.arange(n))]
 H=np.array([bin(i).count("1")for i in range(len(p))])
 coeff=p@np.eye(n+1)[H]
 if coeff.min()<1e-13:return
 q=np.eye(n+1)[H].T*p/coeff[:,None]
 if show: print(n,np.round(coeff,7),'imag',np.max(abs(np.roots(coeff).imag)),flush=True)
 for i in range(n):
    d=q[i]-q[i+1]
    flowvalue,A=flow(d)
    if flowvalue>1e-8: print('fail',n,i,flowvalue,A,flush=True);return i
 return -1
if __name__=='__main__':
 for n in range(2,12): checks(kernel([n]))
 for shape in [(2,3),(3,3),(2,5),(2,2,2)]: checks(kernel(shape))
