from returns import *
def tilt_test(P,r):
    p=pi(P,r);n=len(P);H=np.array(list(p));G0=G(P);d=(H-mean(p))@G0
    def diff(i):
        mu={x:-dx[i]*p[x] for x,dx in zip(p,d) if dx[i]<0}
        nu={x:dx[i]*p[x] for x,dx in zip(p,d) if dx[i]>0}
        return lib.dominated({x:w/sum(mu.values()) for x,w in mu.items()},{x:w/sum(nu.values()) for x,w in nu.items()})
    return max(diff(i) for i in range(n))
if __name__=='__main__':
    for T,P,U,r,Q in allcases():print(T,r,tilt_test(Q,r),tilt_test(P,r))
    print('one-site',tilt_test(np.zeros((1,1)),'SSM'))
