#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
#include <assert.h>
static uint64_t s[4]={187634987983ul,239888067ul,6743824932946658ul,938235823ul};
static inline uint64_t rot(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(void){
    uint64_t r=rot(s[1]*5,7)*9,t=s[1]<<17;
    s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rot(s[3],45);
    return r;
}
static uint64_t bits;
static int count;
static inline int dir(void){if(!count){bits=rnd();count=64;}count--;int r=(bits&1)*2-1;bits>>=1;return r;}
#define N 4096
#define Q (2*N)
int h[N],h1[N],from[N],last[N],pre[N],a[N],size[N],hole[N],q[Q];
int find(int x){if(a[x]!=x)a[x]=find(a[x]);return a[x];}
int main(int argc,char**argv){
 int n=atoi(argv[1]),M=atoi(argv[2]);assert(n>1&&n<=N);
 double sh=0,smov=0,tlen=0,f=0,g=0,f2=0,g2=0,ds=0,full=0;int big=0;double val=0;
 for(int k=0;k<M;k++){
   int t=0,l=0,r=0;
   for(int i=0;i<n;i++){
     h[i]=dir()>0;
     from[i]=-1; last[i]=0;pre[i]=-1;
     if(!h[i])q[r++]=i;
     a[i]=i;size[i]=hole[i]=0;
   }
   while(l<r){
      int y=q[l++%Q],x=y+dir();t++;
      if(x<0||x>=n)continue;
      pre[x]=last[x];last[x]=t;from[x]=y;
      h[x]^=1;
      if(!h[x]){q[r++%Q]=x;q[r++%Q]=x;}
      assert(r-l<=n&&r<(1<<30));
   }
   for(int i=0;i<n;i++)if(h[i]&&from[i]>=0){
     int z=2*from[i]-i;
     if(0<=z&&z<n&&(h[z]?pre[z]:last[z])<last[i])a[find(z)]=find(i);
   }
   for(int i=0;i<n;i++){
      int x=find(i);size[x]++;
      if(!h[i])hole[x]++;
      assert(hole[x]<2);
   }
   double F=0,G=0;
   for(int i=0;i<n;i++){
      if(!h[i]){sh++;smov+=(size[a[i]]>1);tlen+=size[a[i]];if(size[a[i]]>big)big=size[a[i]];}
      if(hole[a[i]])val+=1./(size[a[i]]*size[a[i]]);
      if(i>0){
        int x=a[i-1],y=a[i];assert(x!=y);
        F+=(!h[i]&&!h[i-1]);G+=((double)hole[x]*hole[y])/(size[x]*size[y]);
      }
   }
   f+=F;g+=G;f2+=F*F;g2+=G*G;ds+=(F-G)*(F-G);
   if(t==0)full++;
 }
 printf("%d %d holes %.5g movable %.4f meanlen %.5g longest %d eprod %.6g adjacent %.6g %.6g z %.4g vfrac %.4f\n",n,M,sh/M/n,smov/sh,tlen/sh,big,val/sh,f/M/(n-1),g/M/(n-1),(f-g)/sqrt(ds),(g2-g*g/M)/(f2-f*f/M));
}
