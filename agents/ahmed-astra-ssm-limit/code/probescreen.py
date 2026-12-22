from monoprobe import *
from fast_return import ex
def run(kind,n,I=[0],M=1000):
  low=1.; record=None
  for i in range(M):
    P=ex(kind,n)
    s=np.random.uniform(.05,.95)
    try:
        a=probe(P[:n,:n],I,s)[1]
        b=probe(P,I,s)[1]
    except (np.linalg.LinAlgError,ValueError):continue
    if b-a<low:
        low=b-a;record=(P.tolist(),s,a,b)
    if low<-.01:break
  print(kind,n,I,low,record if low<-1.e-7 else '',flush=True)
np.random.seed(137)
for kind in ['tree','undirected','directed','symmetric']:
 for n in [2,3,4,5]:
    run(kind,n,M=1800)
    if n>=3:run(kind,n,[0,1],M=1000)
