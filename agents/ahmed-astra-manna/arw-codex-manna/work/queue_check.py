"""Direct verification of the joint occupation identity by finite linear solves.
At a service epoch h is stable, and d+1 is the pending count, including the next service.
The excursion starts at pi_P and one pending input. Each marked exit inserts a pending input.
"""
from returns import *
import scipy.sparse as sp,scipy.sparse.linalg as sl
import collections
def check(P,Q,c,b,r):
    n=len(P);assert np.allclose(Q+np.outer(c,b),P)
    assert abs(b.sum()-1)<1.e-10
    h=G(Q)@c; B,K,_=rule(r);p=pi(P,r);q=pi(Q,r)
    st=[];idmap={};rows=[];cols=[];vals=[];epochs=[];final=[]
    def sid(s):
        if s not in idmap:idmap[s]=len(st);st.append(s)
        return idmap[s]
    def send(dest,v):
        if v>0:rows.append(sid(dest));cols.append(idx);vals.append(v)
    # u is the vector of unprocessed active particles (ARW only);
    # for thresholds simply combine them into the local heights.
    zero=(0,)*n
    init=[(sid((s,zero,1)),v) for s,v in p.items()]
    jump=[]
    for i,row in enumerate(Q):
        pp=np.r_[row,1-row.sum()-c[i],c[i]] # sink, then mark
        moves=collections.defaultdict(float)
        for tup in itertools.product(np.where(pp>1e-14)[0],repeat=B+1):
            delta=np.bincount(tup,minlength=n+2);delta[i]-=B+1
            moves[tuple(delta)]+=np.prod(pp[list(tup)])
        jump.append([(np.array(z[:-2]),z[-1],w) for z,w in moves.items()])
    for idx,(s,u,d) in enumerate(st):
        def arrival(j,prob,pen,pend):
            if r!='ARW':
                new=list(s);new[j]+=1;send((tuple(new),zero,pend),prob)
            else:
                for l,w in enumerate(K[s[j]]):
                    a=list(s);a[j]=l
                    z=list(pen);z[j]+=s[j]+1-l
                    send((tuple(a),tuple(z),pend),prob*w)
        if r=='ARW' and any(u):
            i=next(i for i,val in enumerate(u) if val);z=list(u);z[i]-=1
            send((s,tuple(z),d+1),c[i]);send((s,tuple(z),d),1-Q[i].sum()-c[i])
            for j in np.flatnonzero(Q[i]):arrival(j,Q[i,j],z,d)
        elif max(s)>B:
            i=next(i for i,val in enumerate(s) if val>B)
            for z,y,t in jump[i]:send((tuple(s+z),zero,d+y),t)
        elif d:
            epochs.append((idx,s,d-1))
            for j in np.flatnonzero(b):arrival(j,b[j],zero,d-1)
        else:final.append((idx,s))
    N=len(st);A=sp.csc_matrix((vals,(rows,cols)),shape=(N,N))
    v=np.zeros(N)
    for i,t in init:v[i]=t
    y=sl.spsolve(sp.identity(N,format='csc')-A,v)
    tau=sum(y[i] for i,s,d in epochs)
    m=collections.defaultdict(float);pm=np.zeros(n*B+1);ed=0.
    for i,s,d in epochs:
        if y[i]==0:continue
        t=y[i]/tau;m[s]+=t;ed+=d*t
        z=marks({s:1.},h)
        pm[d:d+len(z)]+=t*z[:len(pm)-d]
    enderr=max(abs(y[i]-p.get(s,0)) for i,s in final)
    occerr=max(abs(m[s]-q.get(s,0)) for s in set(m)|set(q))
    lawerr=max(abs(pm-marks(p,h)))
    errors=[enderr,occerr,lawerr,abs(1/tau-(1-b@h)),abs(ed-(mean(p)-mean(q))@h)]
    print('states',N,'mean D %.10g'%ed,'max error %.4g'%max(errors))
    assert max(errors)<1.e-10
if __name__=='__main__':
    for T,P,U,r,Q in allcases():
        if len(P)>len(Q):
            i=next(x for x in range(len(P)) if x not in U)
            R=P.copy();R[:,i]=0
            print(T,r,end=' ');check(P,R,P[:,i],np.eye(len(P))[i],r)
        else:
            for i in np.where((P-Q).sum(1)>0)[0]:
                R=P.copy();R[i]=Q[i];v=P[i]-Q[i]
                print(T,r,i,end=' ');check(P,R,np.eye(len(P))[i]*sum(v),v/sum(v),r)
    print('one site',end=' ');check(np.array([[.5]]),np.zeros((1,1)),np.array([.5]),np.ones(1),'SSM')
