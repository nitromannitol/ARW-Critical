#include <cmath>
extern "C" double energy(int n,double* x,double* grad,double* target,double* weight){
  double out=0;
  for (int i=1;i<n;i++){
    for(int j=0;j<i;j++){
      double a=x[2*i]-x[2*j], b=x[2*i+1]-x[2*j+1];
      double r=sqrt(1e-10+a*a+b*b);
      double q=r-target[n*i+j], w=weight[n*i+j];
      double e=2*w*q;
      out+=w*q*q;
      if(r<.88 && target[n*i+j]>1.01){
        double s=r-.88;
        e+=2*s;
        out+=s*s;
      }
      double h=e/r;
      grad[2*i]+=a*h; grad[2*j]-=a*h;
      grad[2*i+1]+=b*h; grad[2*j+1]-=b*h;
    }
  }
  return out;
}
