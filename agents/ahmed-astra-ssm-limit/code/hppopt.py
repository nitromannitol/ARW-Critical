from sym import *
from scipy.optimize import minimize

def angleopt(p,nstart=4):
 n=int(round(np.log2(len(p))))
 E=seq(n)
 worst=0
 for i in range(n):
    term=p/np.sqrt(np.sum(p*p))
    u=np.delete(E,i,axis=1)
    def fun(a,grad=True):
        cs=np.array([np.cos(a),1j*np.sin(a)])
        Z=cs[u.astype(int),np.arange(n-1)]
        Q=Z.prod(axis=1)*term
        t=np.array([Q@(1-E[:,i]),Q@E[:,i]])
        if not grad:
            return -np.cos(np.angle(t[0]/t[1]))
        dcs=np.array([-np.sin(a),1j*np.cos(a)])
        G=dcs[u.astype(int),np.arange(n-1)]*(Q[:,None]/Z)
        d=(G.T@(1-E[:,i]))/t[0]-(G.T@E[:,i])/t[1]
        ang=np.angle(t[0]/t[1])
        return np.cos(ang),-np.sin(ang)*d.imag
    for x in range(nstart):
        t=minimize(fun,np.random.uniform(-1.57,1.57,n-1),jac=True,method='BFGS')
        if t.fun<worst or (i==0 and x==0):
            idx=[i,np.tan(t.x).tolist()];worst=t.fun
        if t.fun< -1e-4:return worst,idx
 return worst,idx
if __name__=='__main__':
 np.random.seed(554)
 for box in [[n] for n in range(2,11)]+[[2,2],[2,3],[2,4],[3,3],[2,2,2]]:
    val,where=angleopt(sorted_stat(kernel(box)),9)
    print('lattice', box,val,where,flush=True)
 for loop in (0.,.99):
    for path in [True,False]:
        for n in range(3,8):
            best=1
            for t in range(200):
                P=sym(n,np.random.uniform(1,6),loop,path)
                try:p=stationary(P)
                except Exception:continue
                if p.min()<1.e-8:continue
                val,where=angleopt(p,2)
                if val<best:best=val
                if val< -1.e-5:
                    val,where=angleopt(sorted_stat(P),5)
                    if val< -1.e-5:
                        print('FAIL',path,loop,n,val,where,P.tolist(),flush=True);break
            print('best',path,loop,n,best,flush=True)
            if best<-.001:break
