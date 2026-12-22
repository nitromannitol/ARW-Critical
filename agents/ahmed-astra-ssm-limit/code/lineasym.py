from sym import sorted_stat
from cov import kernel
import numpy as np
import sys
for n in range(5,int(sys.argv[1])+1):
    w=sorted_stat(kernel([n]))
    # use triple holes
    v=[w.reshape(2**l,16,2**(n-4-l)).sum((0,2)) for l in range(n-3)]
    m=np.array([x[4]-x[2] for x in v])* (n+1)
    print(n,m.round(8))
