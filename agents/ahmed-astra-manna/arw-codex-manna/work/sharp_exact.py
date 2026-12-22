if __name__=='__main__':
    from certificate import stationary,F
    from math import log1p
    for a in (F(1,8),F(1,32),F(1,128),F(1,512),F(1,2048),F(1,8192)):
        Q=[[0,a,0],[1-a,0,a],[0,1-a,0]]
        P=[row[:] for row in Q];P[2][0]=a
        y=stationary(P,law=True)[0]/stationary(Q,law=True)[0]-1
        ratio=log1p(float(y))/(-log1p(-float(a**3/(1-2*a*(1-a)))))
        print('edge',a,'empty lower bound',ratio)
