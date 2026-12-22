from backward import *
for t in [.01,.05,.1,.2,.3]:
    for s in [.01,.05,.15,.3]:
        P=np.array([[0,.66,t,0],[.987,0,0,0],[0,0,0,.5],[s,0,0,0]])
        p=pi(P);v=[c[3,3] for S,k,c in back(P,'SSM',p,np.eye(4,dtype=int),False) if S==(2,)]
        print(t,s,v,sum(v))
