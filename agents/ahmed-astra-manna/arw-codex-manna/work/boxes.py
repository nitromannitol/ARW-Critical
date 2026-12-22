"""Numerical screening of rectangular wired nearest-neighbor boxes."""
from returns import *
from functools import lru_cache
def box(shape):
    z=np.array(list(itertools.product(*(range(i) for i in shape))))
    return (np.abs(z[:,None,:]-z[None,:,:]).sum(2)==1)/(2.*len(shape))
@lru_cache(maxsize=200)
def profile(shape,r):
    p=pi(box(shape),r)
    return mean(p).reshape(shape)
def run(shape,r):
    f=profile(shape,r); out=[]
    for j in range(len(shape)):
        for k in range(1,shape[j]//2+1):
            blocks=[]
            for l in [k,shape[j]-k]:
                s=list(shape);s[j]=l
                blocks.append(profile(tuple(s),r))
            d=f-np.concatenate(blocks,axis=j)
            out.append([d.sum(),d.take(range(k),axis=j).sum(),d.take(range(k,shape[j]),axis=j).sum(),d.min()])
    if out: print(shape,r,'min split, left, right, site',np.min(out,axis=0),'mass',f.sum(),flush=True)
if __name__=='__main__':
    for kind in ['SSM','thr3','ARW']:
        for n in range(2,12 if kind=='SSM' else (7 if kind=='thr3' else 8)):run((n,),kind)
        for s in [(1,4),(2,2),(2,3),(2,4),(2,5),(3,3),(2,2,2)]:
            if np.prod(s)<=(10 if kind=='SSM' else 6):run(s,kind)
