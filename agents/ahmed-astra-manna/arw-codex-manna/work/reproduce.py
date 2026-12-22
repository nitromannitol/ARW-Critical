"""Run from workspace root with ~/opt/anaconda3/bin/python3 -B work/reproduce.py.
Compile cc -O3 inputs/solvers/stat.c -o work/stat first."""
import sys,importlib.util,pathlib
import numpy as np
sys.path.insert(0,'inputs/solvers')
import lib
lib.EXE='work/stat'
spec=importlib.util.spec_from_file_location('wire','inputs/solvers/stat.py')
wire=importlib.util.module_from_spec(spec)
spec.loader.exec_module(wire)
np.set_printoptions(precision=10,suppress=False,linewidth=120)
def path(n):return lib.path(n)
def rule(name):
    return wire.rule(name) if name!='thr3' else wire.rule('thr',a=3)
def restrict(P,U): return P[np.ix_(U,U)]
def pi(P,r='SSM',check=False):
    R = {'SSM':lib.SSM,'thr3':lib.THR3,'ARW':lib.ARW(.5)}[r]
    a=lib.run(P,R,hb=22 if len(P)>8 else 18)
    if check:
        b=wire.stationary(P,rule(r))
        err=max(abs(a.get(x,0)-b.get(x,0)) for x in set(a)|set(b))
        assert err<1e-11,err
        print('C/Python largest state error %.3g'%err)
    return a
def mean(p):return np.array(list(p.values()))@np.array(list(p))
def G(P):return np.linalg.inv(np.eye(len(P))-P)
def reversible(W,k):return W/(W.sum(1)+k)[:,None]
W=np.array([[0.,1,0],[1,0,10],[0,10,0]])
B=reversible(W,[.01,.01,.1])
F=np.array([[0,.24,.04],[.002,0,.66],[.013,.987,0]])
E=np.array([[0,.967],[.996,0]])
Ep=np.array([[0,.968],[.999,0]])
O=np.array([[0,.9518154193,.04776092831],[.6237691888,0,8.298544e-5],[.001133374747,.3676973242,0]])
def examples():
    for T,P,U,r in [('interval',path(8),list(range(7)),'SSM')]+[('path3',B,[1,2],r) for r in ['SSM','thr3','ARW']]+[('count',F,[1,2],'SSM'),('edges',Ep,[0,1],'SSM'),('coupling',O,[0,1],'SSM')]:
        yield T,P,U,r,E if T=='edges' else restrict(P,U)
def nested():
    yield 'interval',path(8),list(range(7)),[0]
    W4=np.zeros((4,4));W4[:3,:3]=W;W4[2,3]=W4[3,2]=.005
    yield 'rev4 replacement',reversible(W4,[.01,.01,.095,.5]),[1,2,3],[2]
    M=np.zeros((5,5));M[:3,:3]=F;M[1,3]=.01;M[3,4]=.5;M[4,1]=.01
    yield 'asym5 replacement',M,[1,2,3,4],[1]
if __name__=='__main__':
    for T,P,U,r,Q in examples():
        print(T,r, 'U', U)
        a,b=pi(Q,r,len(Q)<5),lib.marg(pi(P,r,len(P)<5),U)
        print('mean',mean(a),'->',mean(b))
        p0=lambda d: d.get((0,)*len(U),0.)
        print('P0 %.10f -> %.10f P>=1 %.10f -> %.10f'%(p0(a),p0(b),1-p0(a),1-p0(b)))
        print('M', (mean(b)-mean(a))@G(Q),'forward/reverse Strassen deficits',lib.dominated(a,b),lib.dominated(b,a))
        if len(Q)<=2:print('potential Strassen deficit',lib.dominated_order(a,b,lib.pot_leq(Q)))
    print('one-site input', [lib.stab(np.zeros((1,1)),lib.B1(1,0),[h],hb=10) for h in [1,2]])
    for T,P,V,U in nested():
        m=mean(pi(P));q=restrict(P,V);m0=mean(pi(q));mU=mean(pi(restrict(P,U)))
        print('nested',T,'U',U,'V',V,'nested diff',(m[U]-m0[[V.index(x) for x in U]])@G(restrict(P,U)), 'direct M', (m[V]-m0)@G(q),m[U]-mU)
    for n in range(1,12):
        a=pi(path(n));m=mean(a)
        print(n,'endpoint %.10f, total %.10f'%(m[0],m.sum()),'min M',min((m[:-1]-prev)@G(path(n-1))) if n>1 else '-')
        prev=m
