from certificate import *
def gap(P):
    m=stationary(P)[0];dm=stationary(P,(2,3))[0]
    R=[r[1:] for r in P[1:]]
    x=solve(identminus(P),[0,0,1,0])[3]-solve(identminus(R),[0,1,0])[2]
    print("m,dm,ref,ratio",float(m),float(dm),float(x),float(max(dm/m,-dm/(1-m))/x))
    return max(dm/m,-dm/(1-m))/x
if __name__=='__main__':
    P=[[0,.998020902235936,6.454691613983184e-09,.001879091309372386],[.8738671355641456,0,7.792674510254534e-09,1.2040262852736334e-08],[.00019045523879212306,.00026260209862503166,0,.9994469426625828],[.626172650336985,4.582224989029858e-06,.0112872600050965,0]]
    for k in [9,6,5,4]:
        gap([[F(str(round(x,k))) for x in r] for r in P])
