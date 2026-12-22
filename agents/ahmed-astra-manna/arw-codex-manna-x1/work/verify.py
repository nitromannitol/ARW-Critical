from test import *
from trace import trace
def check(p,x,k):
    S=[i for i in range(len(p)) if i!=x]
    v=law(p,k)
    y=law(trace(p,S),k) if S else {():1.}
    from collections import defaultdict
    zz=defaultdict(float)
    for h,w in y.items():
        for d in range(k or 2):zz[h[:x]+(d,)+h[x:]]+=w/(k or 2)
    tv=sum(abs(v.get(f,0.)-zz[f]) for f in set(v)|set(zz))/2
    cap=((k or 2)-1)/2
    cost=mn(v)[x]-cap
    ub=cap*(G(p)[x,x]-1)
    assert tv<cost+1.e-10 and cost<ub+1.e-10
    return tv,cost,ub
if __name__=='__main__':
    for name,p,S,k,t in tests():
        x=len(p)-1 if t is not None else next(i for i in range(len(p)) if i not in S)
        print(name,check(p,x,k))
        if t is not None: print(name+' base',check(t,x,k))
        q=pair(p,S,t)
        a,b=law(q,k),lib.marg(law(p,k),S)
        print('Strassen and reverse',lib.dominated(a,b),lib.dominated(b,a))
    print('singleton',check(np.zeros((1,1)),0,2))
