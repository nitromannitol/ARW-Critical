import numpy as np,itertools,sys
from cov import kernel,stat
sys.path.append('inputs/round2-fable')
import engine
def law(n,box=None,source=0,exit=0,a=1):
    P=kernel(box or [n])
    N=engine.Net(P,engine.rule('SSM'))
    X,p=stat(P)
    start={}
    for s,wt in zip(X,p):
        h=s.astype(int)
        pend=np.zeros(len(h),dtype=int)
        pend[source]=2*((h[source]+a)//2)
        h[source]=(h[source]+a)%2
        start[tuple(h),tuple(pend)]=wt
    probs=N.absorb(start,{(exit,n)},8)
    return np.cumsum([m.sum() for m in probs])
if __name__=='__main__':
    for a in (1,2,3):
        print('Cumulatives',a,flush=True)
        for i in range(2,8):
            print(i,np.round(law(i,a=a),7),flush=True)
