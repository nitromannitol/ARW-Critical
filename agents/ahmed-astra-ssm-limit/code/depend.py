import numpy as np,itertools,importlib.util
from cov import kernel
spec=importlib.util.spec_from_file_location("lm","work/lambda.py")
lm=importlib.util.module_from_spec(spec)
spec.loader.exec_module(lm)
def deriv(P,t):
    X=np.array(list(itertools.product([0,1],repeat=len(P))))
    grad=[]
    for i in range(len(P)):
        p=lm.mass(P,t+1e-6j*np.eye(len(P))[i],X)
        grad.append((p.imag@X)/1e-6)
    return np.array(grad)
for t in (0,.5,-.45,-.97):
    for box in [[5],[7],[8],[2,3]]:
        try:
            H=deriv(kernel(box),t)
            print(box,t,'first',np.round(H[:,0],7),'mid',np.round(H[:,len(H)//2],7),flush=True)
        except np.linalg.LinAlgError:print('sing')
