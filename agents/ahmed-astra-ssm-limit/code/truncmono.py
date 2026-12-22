exec(open('work/trunct.py').read().split('def diag')[0].replace('return T','return T,seq'))
for k in (1,2,3,4):
    T,seq=trunc(k)
    A=T[0]+T[1]
    e,V=la.eigs(A,k=1,which='LM',tol=1e-12)
    v=V[:,0].real
    q=T[1]@v/(e[0].real*v)
    Y=np.array(seq)
    order=(Y[:,None,:]<=Y[None,:,:]).all(2)
    diff=(q[None,:]-q[:,None])*order
    i,j=np.unravel_index(diff.argmax(),diff.shape)
    print(k,q[0],q.max(),q.min(),diff.min(),diff.max(),seq[i],seq[j],q[i],q[j])
