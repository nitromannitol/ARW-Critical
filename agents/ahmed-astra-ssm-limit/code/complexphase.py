from lambda_impl import mass
from cov import kernel
import numpy as np
from fast_return import seq
def test(n,r):
 X=seq(n)
 x=np.arange(60)
 q=r*np.exp(2j*np.pi*(x+.05)/len(x))
 vals=[]
 for z in q:
    p=mass(kernel([n]),z,X)
    vals.append([p@X[:,n//2],p@np.prod(X[:,n//2-1:n//2+1],1),np.max(abs(p)),np.sum(abs(p))])
 vals=np.array(vals)
 print(n,r,'max',np.round(abs(vals).max(0),4),'muex',np.round([vals[:,0].real.min(),vals[:,0].real.max()],6),'arg',np.argmax(abs(vals),0),flush=True)
for n in range(2,10):
 for r in [.995,1.05]:
    test(n,r)
