import itertools,collections,numpy as np
def configs(t,q):
    n=len(q);m=sum(q)
    C=collections.Counter()
    Ls={}
    for X in itertools.product(range(2),repeat=m):
        used=[0]*n;z=list(t);Y=[0]*n
        while max(z)>=2:
            i=np.argmax(z)
            if used[i]>=q[i]:break
            z[i]-=2
            for _ in range(2):
                bit=X[sum(q[:i])+used[i]]
                Y[i]+=bit;used[i]+=1
                j=i+2*bit-1
                if 0<=j<n:z[j]+=1
        if tuple(used)==q and max(z)<=1:
            C[tuple(Y)]+=1;Ls[X]=True
    return C,Ls
def fail(C):
    for x,y in itertools.combinations(C,2):
        if len(set(i%2 for i in range(len(x)) if x[i]!=y[i]))>1:continue
        u=tuple(map(min,x,y));v=tuple(map(max,x,y))
        if C.get(u,0)*C.get(v,0)<C[x]*C[y]:
            return x,y,u,v,list(map(C.get,[x,y,u,v]))
def check(n,q):
    got=[None,None];checked=0
    for t in itertools.product(range(2+max(q)),repeat=n):
        if max(t)<2 or sum(t)>n+q[0]+q[-1]:continue
        W=configs(t,q);checked+=1
        for j,C in enumerate(W[:1]):
            if got[j]:continue
            e=fail(C)
            if e:
                got[j]=e;print('failed',n,t,q,j,e,flush=True)
        if got[0]:break
    print('checked',q,checked,[bool(x) for x in got],flush=True)
if __name__=='__main__':
 for q in [(2,4,2),(4,2,2),(2,2,4,2),(4,4,2),(4,2,4)]:
    check(len(q),q)
