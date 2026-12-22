from sym import *
np.random.seed(413)
for kind in ['sym','undirected','direct','slo','stoch','systoch']:
 for n in (3,4,5,6):
    counts=2000 if n!=5 else 500
    for j in range(counts):
        P=sym(n,4.,.99*(kind=='slo'),bool(j%2))
        if kind=='undirected':
            P=ex(kind,n-1)
        if kind=='systoch':P+=np.diag(1-P.sum(1))
        if kind in ('direct','stoch'):
            P=np.exp(np.random.uniform(-5,5,(n,n)))
            if j%2:P*=1-np.eye(n)
            P/=P.sum(1)[:,None]+np.exp(np.random.uniform(-5,4,(n,1)))*(kind=='direct')
        P*=np.random.choice([.7,.96,.992,.9995])
        try:
            w=(stationary(P)-stationary(P*.9999))/.0001
            X=seq(n)
            v=upper(n)@w if n<=5 else np.r_[(X.T@(w[:,None]*X)).flatten(), -((1-X).T@(w[:,None]*(1-X))).flatten()]
            if v.min()< -1.e-5:
                q=(sorted_stat(P)-sorted_stat(P*.9999))/.0001
                if np.max(abs(w-q))<1.e-6:
                    print(kind,n,v.min(),v.argmin(),w@X,P.tolist(),flush=True)
                    break
        except Exception:continue
    print('done',kind,n,j,flush=True)
