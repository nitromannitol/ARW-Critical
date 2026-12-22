from returns import *
def test(P,U,r='SSM'):
    V=sorted(set(range(len(P)))-set(U))
    return mean(pi(P,r)).sum()-mean(pi(restrict(P,U),r)).sum()-mean(pi(restrict(P,V),r)).sum()
if __name__=='__main__':
    for T,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases()):
        vals=[test(P,[i for i in range(len(P)) if (m>>i)&1],r) for m in range(1,1<<(len(P)-1))]
        print(T,r,'min bipartition',min(vals),'specified split',test(P,U,r) if len(P)>len(U) else None,flush=True)
    print('one site identity (no nontrivial split)')
    for n in range(4,8):
        for a in (1/4,1/8,1/12,1/20):
            P=a*np.eye(n,k=1)+(1-a)*np.eye(n,k=-1);P[-1]=0;P[-1,0]=a
            print('biased',n,a,test(P,list(range(n-1))),flush=True)
