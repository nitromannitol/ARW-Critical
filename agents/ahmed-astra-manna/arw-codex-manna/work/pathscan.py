from fourier import *
v=[]
for a in [1/2,2/3,3/4,4/5,5/6,.9]:
 for b in [1/2,1/3,.4,.25,.2,.1,.05]:
    for k in [.01,.02,.025,.05,.1,.15,.2,.25]:
        for e in [.0005,.001,.002,.005,.01,.02,.05]:
            for d in [1-e,1-2*e,1-4*e]:
                P=np.array([[0,a,0,0],[b,0,1-b-k,0],[0,d,0,e],[0,0,1,0]])
                v.append(P)
P=np.array(v)*(1.-2.e-8);m,p,F,*_=spectral(P,None,True);u,q,H,*_=spectral(P[:,:3,:3],None,True);w=p[:,:2].sum(1)-q[:,0]
w[np.maximum(np.linalg.cond(F),np.linalg.cond(H))>1.e7]=0
for i in w.argsort()[::-1][:25]:
 print('%.9g, %.3g'%(w[i],np.linalg.cond(F[i])),v[i][[0,1,1,2,2],[1,0,2,1,3]])
