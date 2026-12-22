from check import *
def test(t):
    name,P,U,r,Q=t
    s=lib.restrict(P,U) if Q is None else Q
    p=law(s,r);y=law(P,r);B=r-1 if type(r)==int else 1
    mp=mean(y);ms=mean(p);gp=G(P);gs=G(s)
    gains=[];costs=[];moves=[];corr=[]
    for i,x in enumerate(U):
        hs=np.zeros(len(P));hs[U]=gs[:,i]/gs[i,i];hp=gp[:,x]/gp[x,x]
        assert min(hp-hs)>-1.e-11
        cost=mp@(hp-hs)
        delta=mp[U]@hs[U]-ms@hs[U]
        T=sum(max(0.,sum(w for z,w in y.items() if z[x]>=j)/gp[x,x]-sum(w for z,w in p.items() if z[i]>=j)/gs[i,i]) for j in range(1,B+1))
        assert delta+cost-T>=-1.e-11
        gains.append(delta+cost-T);costs.append(cost);moves.append(delta);corr.append(T)
    print('%-12s least slack %.7g least fixed gain %.7g max correction %.6g'%(name,min(gains),min(moves),max(corr)))
for t in cases():test(t)
