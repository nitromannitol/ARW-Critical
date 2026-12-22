"""Exact-state transitions in floating point for Proposition 7.
Compute the distribution of finite records, keeping all endpoint coordinates.
Thresholds use full topplings. For ARW the comparison uses the fair bit rule.
"""
from check import *
import scipy.sparse as sp
import scipy.sparse.linalg as spl
from collections import defaultdict
def steps(q,c,b,r):
    n=len(q); threshold=isinstance(r,int); k=r if threshold else 2
    space=list(itertools.product(range(k),repeat=n))
    idx={z:i for i,z in enumerate(space)}
    z0=(0,)*n
    nodes=[]; ix={}; rows=[]; cols=[]; vals=[]
    def key(z,p,d):
        obj=(tuple(z),tuple(p),d)
        if obj not in ix:ix[obj]=len(nodes);nodes.append(obj)
        return ix[obj]
    dest=[[(j,w) for j,w in enumerate(list(row)+[c[i],1-c[i]-row.sum()]) if w>1.e-15] for i,row in enumerate(q)]
    def enter(i,z,p,d,j,w):
        if threshold:
            a=list(z);a[j]+=1
            rows.append(i);cols.append(key(a,z0,d));vals.append(w)
        else:
            for u in (0,1):
                a=list(z);a[j]=u
                t=list(p);t[j]+=z[j]+1-u
                rows.append(i);cols.append(key(a,t,d));vals.append(w*.5)
    m=len(space)
    for i,z in enumerate(space):
        for j in np.flatnonzero(b):enter(i-m,z,z0,0,j,b[j])
    terminal=[]
    for i,(z,p,d) in enumerate(nodes):
        if threshold and max(z)>=k:
            x=next(j for j,l in enumerate(z) if l>=k)
            for entry in itertools.product(dest[x],repeat=k):
                a=list(z)+[d,0];a[x]-=k;v=1.
                for j,w in entry:a[j]+=1;v*=w
                rows.append(i);cols.append(key(a[:n],z0,a[n]));vals.append(v)
        elif any(p):
            x=next(j for j,l in enumerate(p) if l>0)
            t=list(p);t[x]-=1
            for j,w in dest[x]:
                if j<n:enter(i,z,t,d,j,w)
                else:rows.append(i);cols.append(key(z,t,d+int(j==n)));vals.append(w)
        else:terminal.append((i,d,idx[z]))
    M=sp.csr_matrix((vals,(np.array(rows)+m,cols)),shape=(len(nodes)+m,len(nodes)))
    lu=spl.splu((sp.eye(len(nodes))-M[m:]).T.tocsc())
    T=np.zeros((1+max(d for _,d,_ in terminal),m,m))
    for start in range(0,m,16):
        sol=lu.solve(M[start:min(start+16,m)].T.toarray())
        for i,d,j in terminal:T[d,start:start+sol.shape[1],j]=sol[i]
    assert abs(T.sum((0,2))-1).max()<1.e-10
    return T,space
def run(name,R,U,r,Q):
    if Q is None:
        x=next(i for i in range(len(R)) if i not in U)
        q=R.copy();q[:,x]=0.
        pairs=[(q,R,R[:,x],np.eye(len(R))[x])]
    else:pairs=[(q,v,c,(v-q).sum(0)/c.sum()) for q,v,c in streams(R,U,Q)]
    for q,v,c,b in pairs:
        T,space=steps(q,c,b,r);n=len(space)
        left=law(q,r);right=law(v,r)
        theta=1-b@G(q)@c
        target=np.array([theta*right.get(z,0) for z in space])
        # deficit is the gap between running maximum and current inputs-minus-marks
        a=np.zeros((sum(space[-1])+1,n));a[0]=[left.get(z,0) for z in space]
        err=abs(a[0]@T.sum(0)-a[0]).max()
        last=a[0];excess=[]
        cap=len(a)
        for k in range(1,257):
            new=np.zeros_like(a)
            record=a[0]@T[0]
            err=max(err,(record-last).max(),(target-record).max(),abs(1-a.sum()))
            new[0]=record;new[:-1]+=a[1:]@T[0]
            for j,H in enumerate(T[1:]):
                new[j:]+=a[:cap-j]@H
            last=record;a=new
            if k in (1,8,64,256):excess.append(record.sum()-theta)
        print('%-12s coordinate error %.3g   excess at 1,8,64,256:'%(name,err), ' '.join('%.5g'%x for x in excess),flush=True)
        assert err<1.e-10
if __name__=='__main__':
    for t in cases():run(*t)
    run('input site',np.zeros((1,1)),[],2,None)
