"""Two-way transport bound for observation windows versus storage removal."""
from test import *
from trace import trace
def check(p,k,x):
    S=sorted(set(range(len(p)))-{x})
    nu=law(trace(p,S),k) if S else {():1.}
    pr=lib.marg(law(p,k),S) if S else {():1.}
    tv=.5*sum(abs(pr.get(h,0)-nu.get(h,0)) for h in set(pr)|set(nu))
    g=G(p)[x,S]
    B=(k or 2)-1
    def tails(l,i):
        return np.array([sum(z for h,z in l.items() if h[i]==r) for r in range(B+1)])
    w=.5*np.array([sum(abs(tails(pr,i)-tails(nu,i))) for i in range(len(S))])
    assert tv<=B*sum(g)/4+1e-11 and all(w<=B*g/4+1e-11)
    return tv,B*sum(g)/4,max(list(w-B*g/4)+[0.])
for name,p,U,k,t in list(tests())+[('one',np.zeros((1,1)),[0],2,None)]:
    for r in ([t,p] if t is not None else [p]):
        a=[check(r,k,x) for x in range(len(r))]
        print(name,max(a),max(v[-1] for v in a))
