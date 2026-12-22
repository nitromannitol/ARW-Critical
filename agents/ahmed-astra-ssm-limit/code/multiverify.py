from gradmulti import *
def vv(P,R,by):
    val,(C,h,i,j,p,grad,ref)=R
    T=P.copy()
    step=min(1e-5,.5*(1-max(P[i].sum(),P[j].sum())))
    T[i,j]+=step
    if by:T[j,i]+=step
    s=seq(len(P))
    mask=((s[:,list(C)]@(2**np.arange(len(C))))==h)
    a=sorted_stat(P)[mask].sum();b=sorted_stat(T)[mask].sum()
    D=(b-a)/step/(1+by)
    print('verify',p,a,grad,D,D/ref)
P=np.array([[0.0, 0.7353945228796916, 0.0, 0.0, 0.0, 0.0], [0.7353945228796916, 0.0, 0.06281033067043161, 0.0, 0.0, 0.0], [0.0, 0.06281033067043161, 0.0, 0.00695661628183402, 0.0, 0.0], [0.0, 0.0, 0.00695661628183402, 0.0, 0.14182027210599596, 0.0], [0.0, 0.0, 0.0, 0.14182027210599596, 0.0, 0.8579501556014343], [0.0, 0.0, 0.0, 0.0, 0.8579501556014343, 0.0]])
vv(P,score(P,False),False)
