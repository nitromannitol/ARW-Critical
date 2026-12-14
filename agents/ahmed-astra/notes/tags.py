import numpy as np
from functools import cache
from finite import line,rand

def run(g,f):
    n=g.n
    I=np.eye(g.N)
    B=np.c_[g.P,g.exit]
    s=1/(1+g.c)
    rows=[]
    N=np.array([m.bit_count() for m in range(g.N)])
    @cache
    def F(x):
        v=I[sum(1<<i for t,i in x if t=='S')]
        for t,i in x:
            if t!='S':
                v=g.apply(v,i if t=='A' else B[i])
        return v@f
    def marg(x,k):
        return F(x)-F(x[:k]+x[k+1:])
    def ms(x):
        return np.array([marg(x,k) for k in range(len(x))])
    def d(x,i):
        return F(x+(('S',i),))-F(x+(('B',i),))
    def move(x):
        j=next((j for j,(t,i) in enumerate(x) if t=='A'),None)
        if j is None:
            j=next((j for j,(t,i) in enumerate(x) if t=='B'),None)
            if j is None:return [],[0.]*(4+n)
        t,i=x[j]
        y=x[:j]+x[j+1:]
        cur=np.delete(ms(x),j)
        hits=np.zeros(n)
        if t=='B':
            out=[(y+(('A',k),) if k<n else y,r) for k,r in enumerate(B[i]) if r>1.e-16]
        elif ('S',i) in y:
            z=list(y)
            z.remove(('S',i))
            z=tuple(z)
            b=F(z+(('A',i),('B',i)))-F(z+(('A',i),))
            dd=d(z,i)
            return [((('A',i),('B',i))+z,1.)],[dd,dd*(2*b+(2*s[i]-1)*dd),0.,0.,*hits]
        else:
            out=[(y+(('S',i),),s[i]),(y+(('B',i),),1-s[i])]
            hits[i]=s[i]*d(y,i)
        R=sum(r*np.sum((ms(z)[:len(y)]-cur)**2) for z,r in out)
        V=sum(r*(F(z)-F(x))**2 for z,r in out)
        return out,[0.,0.,R,V,*hits]
    z0=tuple(('A',i) for i in range(n))
    states=[z0];ind={z0:0};trans={}
    for a,x in enumerate(states):
        out,t=move(x)
        rows.append(t)
        for y,r in out:
            if y not in ind:
                ind[y]=len(states);states.append(y)
            trans[a,ind[y]]=r
    T=np.eye(len(states))
    for (a,b),r in trans.items():T[a,b]-=r
    gain=np.linalg.solve(T,np.array(rows))[0]
    def fin(m):
        x=tuple(('S',i) for i in range(n) if m>>i&1)
        v=ms(x)
        return [v.sum(),v@v,*[d(tuple(a for a in x if a!=('S',i)),i) if m>>i&1 else 0 for i in range(n)]]
    a=ms(z0)
    want=g.pi@np.array([fin(m) for m in range(g.N)])
    want[:2]-=np.array([a.sum(),a@a])
    var=g.pi@f**2-(g.pi@f)**2
    err=np.r_[gain[0]-want[0],gain[1:4].sum()-want[1],gain[3]-var,gain[4:]-want[2:]]
    print(n,len(states),np.max(np.abs(err)),gain[:4])
if __name__=="__main__":
    np.random.seed(22)
    for n in (2,3,4):
        for g in (line(n),rand(n,.8)):
            run(g,np.array([m.bit_count() for m in range(g.N)]))
            run(g,np.random.normal(size=g.N))

