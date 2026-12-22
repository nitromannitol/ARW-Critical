"""Check the workload inequality with a deterministic truncation and a stopped hitting potential."""
from returns import *
def check(case,P,r):
    s=pi(P,r); n=len(P);err=[];best=[]
    for x in range(n):
        c=P[:,x].copy();Q=P.copy();Q[:,x]=0.
        a=pi(Q,r);g=G(Q);h=g@c;delta=1-h[x];L=h@(mean(s)-mean(a)); B=rule(r)[0]
        assert L>=-1.e-10
        for y in range(n):
            if x==y and n>1:continue
            p=lib.marg(s,[y]);q=lib.marg(a,[y])
            tv=.5*sum(abs(p.get(v,0.)-q.get(v,0.)) for v in set(p)|set(q))
            f=np.zeros(n);v=g[x,y]
            b=min((1+k)*v+L/(k+1) for k in list(range(8))+[16,64,256])
            hpart=h[x]
            for i in range(1,64):
                f=c+Q@f
                hpart=min(hpart,h[x]-f[x]+B*f.sum()*v)
            rhs=b+hpart
            err.append(delta*tv-rhs)
            if rhs>1.e-11:best.append(delta*tv/rhs)
    print(case,r,'max error %.4g ratio %.6g'%(max(err),max(best or [0.])),flush=True)
    assert max(err)<1.e-9
if __name__=='__main__':
    for name,P,U,r,Q in itertools.chain(allcases(),symmetric_edge_cases()):
        check(name+'-large',P,r);check(name+'-small',Q,r)
    check('one',np.zeros((1,1)),'SSM')
