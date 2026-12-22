#include <stdio.h>
#include <math.h>
#include <stdlib.h>
#define N 28
#define M (N*(N-1)/2)
double B[M][M],U[M][N],s0[M],W[N][N],v[N];
int main(int argc,char**argv){
 int n=atoi(argv[1]); if(n>N)return 2;
 int m=n*(n-1)/2; double Z=0;
 for(unsigned sig=0;sig<1u<<n;sig++){
  int s[N];double l[N],r[N],A[N][N],h[N];
  double D=1;
  for(int i=0;i<n;i++){
    s[i]=((sig>>i)&1)*2-1;
    double z=2-(i?s[i]*l[i-1]:0);
    l[i]=s[i]/z;
    D*=z*.5;
  }
  for(int i=n-1;i>=0;i--)r[i]=s[i]/(2-(i+1<n?s[i]*r[i+1]:0));
  for(int j=0;j<n;j++){
   A[j][j]=1.;
   for(int i=j-1;i>=0;i--)A[i][j]=l[i]*A[i+1][j];
   for(int i=j+1;i<n;i++)A[i][j]=r[i]*A[i-1][j];
  }
  double w=1/D;
  Z+=w;
  for(int i=0;i<n;i++){
    h[i]=A[i][0]*r[0]+A[i][n-1]*l[n-1];
    v[i]+=w*h[i]; for(int j=0;j<n;j++)W[i][j]+=w*A[i][j];
  }
  int t=0;
  for(int i=0;i<n;i++)for(int k=i+1;k<n;k++,t++){
     s0[t]+=w*h[i]*h[k];
     for(int j=0;j<n;j++)
        U[t][j]+=w*(A[i][j]*h[k]+(h[i]-A[i][j]*h[j])*A[k][j]);
  }
  int u=0;
  for(int j=0;j<n;j++)for(int p=j+1;p<n;p++,u++){
     double v0=w/(1-A[j][p]*A[p][j]);
     int t=0;
     for(int i=0;i<n;i++){
        double a=v0*(A[i][j]-A[i][p]*A[p][j]);
        double b=v0*(A[i][p]-A[i][j]*A[j][p]);
        for(int k=i+1;k<n;k++)B[u][t++]+=a*A[k][p]+b*A[k][j];
     }
  }
 }
 for(int i=0;i<n;i++){
    printf("%.16g",v[i]/Z);for(int j=0;j<n;j++)printf(" %.16g",W[i][j]/Z);puts("");
 }
 for(int i=0;i<m;i++){
    printf("%.16g",s0[i]/Z);for(int j=0;j<n;j++)printf(" %.16g",U[i][j]/Z);
    for(int j=0;j<m;j++)printf(" %.16g",B[j][i]/Z); puts("");
 }
}
