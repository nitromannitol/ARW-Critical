from seedgraph import *
exec(open("selectgraph.py").read().split("rng=")[0])
so=ct.cdll.LoadLibrary('./graph.so')
pt=ct.c_void_p
num=ct.c_double
idx=ct.c_int
so.energy.argtypes=[idx,pt,pt,pt,pt]
so.energy.restype=num
so.separate.argtypes=[idx,idx,pt,pt,pt,num,num]
so.separate.restype=num
def clean(k):
    n,E=get(k)
    p=np.load('obj/sample%d.npy'%k)
    h=nx.Graph()
    h.add_nodes_from(range(n))
    h.add_edges_from(E)
    ed=np.array(list(h.edges()),dtype=np.int32)
    dist=shortest_path(nx.to_scipy_sparse_array(h,dtype=float),directed=False,unweighted=True)
    target=np.ascontiguousarray(dist**.85)
    weights=np.ascontiguousarray(np.maximum(dist,1)**(-4.1))
    def fun(x):
        grad=np.zeros_like(x)
        val=so.energy(n,x.ctypes.data,grad.ctypes.data,target.ctypes.data,weights.ctypes.data)
        val+=so.separate(n,len(ed),x.ctypes.data,grad.ctypes.data,ed.ctypes.data,.74,4.)
        return val,grad
    def opt(p,numiter):
        r=minimize(fun,p.ravel(),jac=True,method='L-BFGS-B',options={'maxiter':numiter,'ftol':1.e-8})
        return r.x.reshape(n,2),r.fun
    def bad(p):
        a,b=p[ed].transpose(1,0,2)
        d=b-a;v1=cross(d[:,None],a[None]-a[:,None]);v2=cross(d[:,None],b[None]-a[:,None])
        hits=v1*v2< -1e-6
        return np.argwhere(np.triu(hits&hits.T,1))
    p,e=opt(p,85)
    r=bad(p)
    rand=Random(120)
    for t in range(13):
        print(k,t,len(r),round(e,3),flush=True)
        if not len(r):break
        cand=[]
        for kk in range(2 if len(r)>3 else 4):
            q=p.copy()
            for i,j in r:
                actions=[]
                for (a,b),(c,d) in [(ed[i],ed[j]),(ed[j],ed[i])]:
                    side=p[d]-p[c]
                    rot=side[::-1]*np.array([-1,1])
                    rot/=np.linalg.norm(rot)
                    for v in (a,b):
                        dd=(p[v]-p[c])@rot
                        acts=(v,c,d,-np.sign(dd)*rot*(abs(dd)+.52))
                        actions.append(((abs(dd)+.2)*h.degree(v)**.42,acts))
                _,(v,c,d,disp)=min(actions,key=lambda a:a[0]*math.exp(rand.gauss(0,.65))) if kk!=3 else sorted(actions,key=lambda a:a[0])[t%4]
                q[v]+=.73*disp
                q[c]-=.27*disp
                q[d]-=.27*disp
            q,e2=opt(q,35)
            r2=bad(q)
            cand.append((len(r2),e2,q,r2))
        num,e2,q,r2=min(cand,key=lambda x:x[:2])
        if num<=len(r) or t%6==5:p,e,r=q,e2,r2
    np.save("obj/pass%d.npy"%k,p)
    print(ed[r])
    if len(r):return
    p,e=opt(p,180)
    if len(bad(p)):return
    np.save('obj/clean%d.npy'%k,p)
if __name__=="__main__":
    for n in sys.argv[1:]:clean(int(n))
