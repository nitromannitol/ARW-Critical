"""Reproducible graph drawings from the single-input jump law on Z^d."""
import math, sys, zlib
from random import Random
from collections import Counter, deque
from pathlib import Path
import numpy as np
from scipy.sparse.csgraph import shortest_path
from scipy.optimize import minimize
import networkx as nx
import ctypes as ct
def sample(rand, d=8, rho=.52, s=.5, stop=6000):
    orig=(0,)*d
    loc={orig:0}
    bit={orig:False}
    arr=deque([orig])
    delivered=[]
    while arr and len(delivered)<stop:
        x=arr.popleft()
        old=bit[x]
        bit[x]=int(rand.random()<s)
        for i in range(1+old-bit[x]):
            axis=rand.randrange(d)
            y=list(x)
            y[axis]+=1 if rand.getrandbits(1) else -1
            y=tuple(y)
            if y not in loc:
                loc[y]=len(loc)
                bit[y]=int(rand.random()<rho)
            delivered.append((loc[x],loc[y]))
            arr.append(y)
    if arr: return
    return len(loc),delivered
def get(idx):
    rng=Random(70214)
    n=0
    while n<=idx:
        g=sample(rng)
        if g and 510<=g[0]<=1100:
            if n==idx:return g
            n+=1
def lay(g,idx):
    N,E=g
    h=nx.Graph()
    h.add_nodes_from(range(N))
    h.add_edges_from(E)
    dist=shortest_path(nx.to_scipy_sparse_array(h,dtype=float),directed=False,unweighted=True)
    gram=-.5*dist**1.6
    gram-=gram.mean(axis=0)[None,:]
    gram-=gram.mean(axis=1)[:,None]
    f,T=np.linalg.eigh(gram)
    pos=np.ascontiguousarray(T[:,-2:]*np.sqrt(f[-2:])[None,:])
    pos+=np.random.default_rng(idx).normal(0,.06,pos.shape)
    energy=ct.cdll.LoadLibrary("./graph.so").energy
    energy.argtypes=[ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_void_p]
    energy.restype=ct.c_double
    for exp, power, its in ((.81,2.1,110),(.85,3.6,190),(.86,4.3,150)):
        target=np.ascontiguousarray(dist**exp)
        weights=np.ascontiguousarray(np.maximum(dist,1)**(-power))
        def fun(x):
            grad=np.zeros_like(x)
            val=energy(N,x.ctypes.data,grad.ctypes.data,target.ctypes.data,weights.ctypes.data)
            return val,grad
        opt=minimize(fun,pos.ravel(),jac=True,method='L-BFGS-B',options={'maxiter':its,'ftol':1.e-9})
        pos=opt.x.reshape(N,2)
    return pos
def buildPDF(output,w,h,content):
    content=zlib.compress(content.encode('ascii'),9)
    objs=[b'<< /Type /Catalog /Pages 2 0 R >>',
    b'<< /Type /Pages /Count 1 /Kids [3 0 R] >>',
    f'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {w} {h}] /Resources << >> /Contents 4 0 R >>'.encode(),
    f'<< /Filter /FlateDecode /Length {len(content)} >>\nstream\n'.encode()+content+b'\nendstream']
    data=b'%PDF-1.4\n%\xed\xec\xaf\xaf\n'
    offsets=[]
    for i,o in enumerate(objs):
        offsets.append(len(data))
        data+=f'{i+1} 0 obj\n'.encode()+o+b'\nendobj\n'
    n=len(data)
    data+=b'xref\n0 5\n0000000000 65535 f \n'
    for o in offsets:data+=f'{o:010d} 00000 n \n'.encode()
    data+=f'trailer << /Size 5 /Root 1 0 R >>\nstartxref\n{n}\n%%EOF\n'.encode()
    Path(output).write_bytes(data)
def draw(idx,rot=None,W=468,H=218):
    N,E=get(idx)
    g=nx.MultiGraph()
    g.add_nodes_from(range(N))
    g.add_edges_from(E)
    bridges=set(tuple(sorted(e)) for e in nx.bridges(g))
    cache=Path('obj/sample%d.npy'%idx)
    if cache.exists():p=np.load(cache)
    else:
        p=lay((N,E),idx)
        np.save(cache,p)
    # Fit orientation to printed page.
    def fit(a):
        z=p@np.array([[math.cos(a),-math.sin(a)],[math.sin(a),math.cos(a)]])
        z-=z.min(axis=0)
        return min((W-6)/z[:,0].max(),(H-6)/z[:,1].max()),z
    if rot is None:rot=max(np.arange(0,180,1),key=lambda a:fit(math.radians(a))[0])
    scale,z=fit(math.radians(rot))
    propor=(W-6,H-6)/z.max(axis=0)
    print(idx,'R',N,'J',len(E),'bridges',len(bridges),'turn',rot,'scale',propor,flush=True)
    z*=np.minimum(scale*1.16,propor)
    z+=([W,H]-z.max(axis=0))/2
    paths=['1 J 1 j\n']
    def pt(t):return '%.2f %.2f'%tuple(t)
    def col(s):return ' '.join('%.3f'%(n/255) for n in bytes.fromhex(s))
    edges=Counter(tuple(sorted(e)) for e in E)
    core=set()
    for group,c,width in ((True,'207985',.88),(False,'D9522F',1.02)):
        paths.append('%s RG %.3f w\n'%(col(c),width))
        for (i,j),m in edges.items():
            if ((i,j) in bridges)!=group: continue
            if not group:core.update((i,j))
            x,y=z[i],z[j]
            d=y-x
            v=np.array([-d[1],d[0]])/np.linalg.norm(d)
            for a in range(m):
                if m==1:paths.append('%s m %s l S\n'%(pt(x),pt(y)))
                else:
                    off=v*(a-(m-1)/2)*2.9
                    paths.append('%s m %s %s %s c S\n'%(pt(x),pt(x+.19*d+off),pt(y-.19*d+off),pt(y)))
    for group,c,width in ((True,'123950',1.91),(False,'AF351C',2.07)):
        paths.append('%s RG %.3f w\n'%(col(c),width))
        for i,x in enumerate(z):
            if (i in core)==group:continue
            paths.append('%s m %s l S\n'%(pt(x),pt(x+np.array([.001,.001]))))
    buildPDF('obj/sample%d.pdf'%idx,W,H,''.join(paths))
if __name__=='__main__':
    for idx in sys.argv[1:]:draw(int(idx))
