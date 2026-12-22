import numpy as np, sys, itertools
sys.path.append('inputs/round2-fable')
from cov import kernel,stat
import engine
def Q(P):
    n=len(P)
    seq=np.array(list(itertools.product([0,1],repeat=n)))
    sign=1-2*seq
    val=np.array([np.linalg.solve(np.eye(n)-s[:,None]*P,s*(1-P.sum(1)))for s in sign])
    F=np.prod(np.where(seq[None,:,:],val[:,None,:],1.),axis=-1)
    if np.linalg.cond(F)>1e6:raise ValueError(np.linalg.cond(F))
    pi=np.linalg.inv(F)[:,0]
    C=np.empty((n,2**n,2**n))
    S=np.eye(2**n)
    for i in range(n):
        pos=seq[:,i]==1
        C[i]=0
        C[i][~pos]=np.linalg.solve(F[np.ix_(pos,~pos)],F[pos])
        assert abs(C[i]@pi).max()<1e-9
    return C,pi
def exits(P,i):
    N=engine.Net(P,engine.rule('SSM'))
    return N.absorb(N.sampler_init(),{(i,len(P))},0,True)[1]/(1-P[i].sum())
def stats(P,i,steps=50):
    n=len(P);d=2**n
    S,pi=Q(P)
    M=np.eye(d)[None,:,:]-S
    G=np.linalg.inv(np.eye(n)-P)
    print('g',G[:,i])
    h=exits(P,i)
    H=h-pi*h.sum()
    b=H[None,:]
    ratio=S.sum(axis=1)/G[:,i,None]
    print('empty cost',ratio@H)
    best=0; path=['']
    for l in range(steps):
        T=b@ratio.T
        a=np.max(abs(T))
        if a>best+1e-9:
            j,k=np.unravel_index(abs(T).argmax(),T.shape)
            best=a
            print(l,round(a,7),path[j][:60],k,flush=True)
        keep=np.argsort(-np.max(abs(T),axis=1))[:80]
        new=np.array([b[keep]@M[k].T for k in range(n)]).reshape(-1,d)
        b=new-(new.sum(axis=1)[:,None]*pi)
        path=[path[j]+str(k) for k in range(n) for j in keep]
    for word in [list(range(n)),[0,1],[n-2,n-1]]:
        A=np.eye(d)
        for k in word:A=M[k]@A
        vals=np.sort(abs(np.linalg.eigvals(A)))
        print('word',word,vals[-4:])
if __name__=='__main__':
    for n in range(2,6):
        P=kernel([n])
        for a in [1,.99,.75]:
            try:stats(a*P,0)
            except ValueError as v: print('singular',v)
