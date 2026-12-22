"""Difference between stationary mean extra visits across the spatial cutoff and the simple walk prediction."""
import numpy as np
def ret(d,n):
    a=np.cos((2*np.arange(n+1)+1)*np.pi/(2*n+2))
    s=sum(np.ix_(*([a]*d)))
    return 1.-1/np.mean(1/(1-s/d))
for line in open('work/meet.txt').read().splitlines()[1:]:
    d,R,h,m,r,*_=list(map(float,line.split()));d,R,r=map(int,(d,R,r))
    p,e,extra,sd,g,full,sdf,side=_
    fixed=ret(d,R);cut=ret(d,r);loss=fixed-cut
    print(d,R,r,'stationary',round(fixed,6),'drift',round(extra-loss,7),'z',round((extra-loss)/sd,2) if sd else '-','ratio',round(extra/loss,4) if loss else '-')
    assert abs(full-fixed)<6*sdf
