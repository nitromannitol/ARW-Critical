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
extern "C" double separate(int n,int l,double* x,double* grad,int* edges,double eps,double w) {
  double out=0.;
  for(int j=0;j<l;j++){
    int u=edges[2*j],v=edges[2*j+1];
    double bx=x[2*v]-x[2*u],by=x[2*v+1]-x[2*u+1];
    double inv=1./(bx*bx+by*by+1.e-10);
    double maxx=fabs(bx)+eps,maxy=fabs(by)+eps;
    for(int i=0;i<n;i++){
      double dx=x[2*i]-x[2*u],dy=x[2*i+1]-x[2*u+1];
      if(fabs(dx)>maxx||fabs(dy)>maxy||i==u||i==v) continue;
      double a=(bx*dx+by*dy)*inv;
      if(a>1.)a=1.;if(a<0.)a=0.;
      dx-=a*bx;dy-=a*by;
      double r=sqrt(dx*dx+dy*dy+1.e-10);
      if(r>=eps)continue;
      double fac=2*w*(r-eps)/r;
      out+=w*(r-eps)*(r-eps);
      grad[2*i]+=fac*dx;grad[2*i+1]+=fac*dy;
      grad[2*u]-=(1.-a)*fac*dx;grad[2*u+1]-=(1.-a)*fac*dy;
      grad[2*v]-=a*fac*dx;grad[2*v+1]-=a*fac*dy;
    }
  }
  return out;
}
