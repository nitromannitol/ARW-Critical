from finite import *
def trigger(g,mark):
 k=mark.max()+1
 n=g.n;N=g.N;M=1<<k
 mats=np.empty((M,n,N,N))
 launch=np.empty((M,N))
 masks=np.arange(M)[:,None]>>np.arange(k)&1
 for m in range(M):
   u=Graph(g.P,g.c,g.exit*masks[m,mark])
   mats[m]=[np.array([u.add(o,i) for o in u.D]) for i in range(n)]
   launch[m]=u.pi.copy()
 for i in range(k):
    ix=masks[:,i]>0
    mats[ix]-=mats[~ix]
    launch[ix]-=launch[~ix]
 assert max(abs(launch.sum(axis=0)-g.pi))<.00001
 return launch,mats
def trial(g,mark,J,random=0):
 launch,mats=trigger(g,mark)
 arr=mats.sum(axis=0)
 N=g.N
 obs=(np.arange(N)[:,None]&np.arange(N)==np.arange(N)).astype(float)
 if not random: cases=it.product(range(g.n),repeat=J)
 else:cases=np.random.randint(g.n,size=(random,J))
 tests=[]
 for inputs in cases:
    k=launch.shape[0].bit_length()-1
    rules=[1<<i for i in range(k)] 
    if J>k:rules+=list(np.random.randint(1,1<<k,size=J-k))
    S={}
    for m in range(1<<k):S[0,m]=launch[m].copy()
    out=np.zeros(N)
    for used in range(1<<J):
      for m in range(1<<k):
        if (used,m) not in S:continue
        data=S.pop((used,m))
        if abs(data).max()<1e-13:continue
        j=next((i for i in range(J) if not used>>i&1 and m&rules[i]==rules[i]),None)
        if j is None:out+=data;continue
        for l,b in enumerate(mats[:,inputs[j]]):
            z=used|1<<j,m|l
            if z not in S:S[z]=np.zeros(N)
            S[z]+=data@b
    assert abs(out.sum()-1.)<1e-6
    d=(out-g.pi)@obs
    tests.append((d.min(),d.argmin(),list(inputs),rules,out))
 return min(tests,key=lambda v:v[0])

