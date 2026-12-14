from seedgraph import *
from scipy.spatial.distance import pdist
import itertools
def cross(d,D):
    return d[...,0]*D[...,1]-d[...,1]*D[...,0]
def report(p,E):
    a,b=p[np.unique(np.sort(E,axis=1),axis=0)].transpose(1,0,2)
    d=b-a
    v1=cross(d[:,None],a[None]-a[:,None])
    v2=cross(d[:,None],b[None]-a[:,None])
    hits=(v1*v2< -1e-5)
    return int(np.sum(hits&hits.T))//2,min(pdist(p))
rng=Random(70214)
for i in itertools.count():
    try:z=np.load(f'obj/sample{i}.npy')
    except:break
    while True:
        g=sample(rng)
        if g and 510<=g[0]<=1100:break
    a,b=report(z,g[1])
    print('%02d %4d  %d crossings  %.2f'%(i,g[0],a,b))
