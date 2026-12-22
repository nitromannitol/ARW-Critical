"""Checks for the block comparison, cycle popping with a source, and length bounds."""
from returns import *
from lists import occupied
def det(P):
    return np.linalg.det(np.eye(len(P))-P)
def check(T,P,U,r,Q):
    n=len(P); V=sorted(set(range(n))-set(U))
    p=pi(P,r); g=G(P); H=np.array(list(p)); w=np.array(list(p.values()))
    q=mean(p)@g+g.diagonal()-1
    assert (q<=(H.max(axis=0)@g)+g.diagonal()-1+1.e-10).all()
    A=np.zeros_like(P); A[np.ix_(U,U)]=Q
    if V:A[np.ix_(V,V)]=restrict(P,V)
    C=det(A)/det(P); p0=pi(A,r)
    err=max(v-C*p0.get(h,0.) for h,v in p.items())
    q0=mean(p0)@G(A)+G(A).diagonal()-1
    # Laplace transform of row lengths at prescribed divergence.
    # Poisson soup + walks vs. cycle popping with added source vertex.
    k=1-P.sum(1)
    u=.19+.68*(1.+np.arange(n))/(n+1)
    T1=u[:,None]*P
    h=G(T1)@(u*k)
    val=det(P)/det(T1)*np.prod(h[None,:]**H,axis=1)
    # compare coefficients in the sink-row variables by eliminating
    # original vertices (each d term gains a multinomial factor that cancels).
    R=np.zeros((n+1,n+1));R[:n,:n]=P;R[:n,n]=k
    R[n,:n]=.55/n
    J=R.copy();J[:n]*=u[:,None]
    b0,b1=det(R)/det(P),det(J)/det(T1)
    h0=[];h1=[]
    for i in range(n):
        r0,r1=R.copy(),J.copy();r0[n,i]=r1[n,i]=0.
        h0.append(det(r0)/det(P)-b0);h1.append(det(r1)/det(T1)-b1)
    val2=det(P)/det(T1)*np.prod((np.array(h1)/h0)[None,:]**H,axis=1)
    delta=np.max(abs(val-val2))
    print(T,r,'block defect %.4g cost %.6g min length gain %.6g source error %.4g'%(max(0,err),C,(q-q0).min(),delta),flush=True)
    assert err<1.e-11 and (q-q0).min()>-1.e-10 and delta<1.e-10
if __name__=='__main__':
    for row in itertools.chain(allcases(),symmetric_edge_cases()): check(*row)
    P=np.zeros((1,1)); check('one',P,[0],'SSM',P)
    a=1./12;P=a*np.eye(5,k=1)+(1-a)*np.eye(5,k=-1);P[-1]=0;P[-1,0]=a
    check('split-five',P,[0,1,2,3],'SSM',P[:-1,:-1])
    # Exact one-way ARW example via the two-phase sampler on an acyclic graph.
    px=.4;py=.8;p=.5
    print('ARW x before',.6,'after',px,'nonempty list probability',1-(1-px)*(1-p*py))
    assert 1-(1-px)*(1-p*py)>=.6>px
    # Discrete Dirichlet solution on [0,4^n] for a chip at the midpoint.
    for n in (2,4,6):
        from scipy.linalg import solve_banded
        L=4**n
        M=np.repeat(np.array([[-.5],[1.],[-.5]]),L-1,axis=1)
        v=np.zeros(L-1);v[0]=.5
        h=solve_banded((1,1),M,v)
        assert abs(h[L//2-1]-.5)<1.e-8
        print('hit at n=%d'%n,h[L//2-1])
    # Fixed-rate ARW, same graph, incomparable active inputs.
    M=np.array([[0.,0.],[.5,0.]])
    for z in ([1,0],[0,3]):
        p=lib.stab(M,lib.ARW(.5),z,hb=12)
        print('ARW input',z,'mean',mean(p)[0],'nonempty',mean(occupied(M,p,np.zeros(2,dtype=int)))[0])
