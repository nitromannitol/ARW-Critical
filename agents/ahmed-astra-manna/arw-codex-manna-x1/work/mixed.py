from test import *
from trace import trace
from flow import check
from engine_mixed import MixedNet
import itertools
def run(p,ks,x):
    n=len(p);S=[i for i in range(n) if i!=x]
    large=MixedNet(p,ks); small=MixedNet(trace(p,S),[ks[i] for i in S])
    dim=len(small.stable)
    h=G(p[np.ix_([x],[x])])@p[np.ix_([x],S)]
    T=(1-h.sum())*np.eye(dim)
    for i,pr in enumerate(h[0]):T+=pr*small.A(i).T
    slices=np.zeros((ks[x][0]+1,dim))
    for f,w in zip(large.stable,large.pi()):
        if w:slices[f[x],small.six[tuple(f[j] for j in S)]]+=w
    return check(slices,T,small.pi(),ks[x][2],small.P)
if __name__=='__main__':
    rng=np.random.default_rng(550)
    cases=[]
    for z in range(48):
        n=2+z%2;p=rng.dirichlet(np.ones(n+1),size=n)[:,:n]
        ks=[rule('chain',K=np.array([list(rng.dirichlet([.7]*(min(i+2,3))))+[0]*max(1-i,0) for i in range(3)])) for _ in range(n)]
        if z%4<2:ks[0]=rule('SSM' if z%4==0 else 'ARW')
        cases.append(run(p,ks,z%n))
    print(len(cases),np.min(cases,axis=0),np.max(cases,axis=0))
