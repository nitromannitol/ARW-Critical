#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
/* xoshiro256** */
static uint64_t s[4]={187634987983ul,239888067ul,6743824932946658ul,938235823ul};
static inline uint64_t rot(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(void){
    uint64_t r=rot(s[1]*5,7)*9,t=s[1]<<17;
    s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rot(s[3],45);
    return r;
}
static uint64_t bits;
static int count=0;
static inline unsigned pairbits(void){if (!count){bits=rnd();count=32;}count--;unsigned a=bits&3;bits>>=2;return a;}
#define MAX 20480
#include <assert.h>
#define D 9
#define N 8
#define S 8
#define M 2048
#define F 24
int g[S][N+1][M],a[N+1][M],e[N+1],alen[N+1];
static const int du[S]={0,1,1,2,2,4,5,6},dv[S]={1,1,2,1,3,4,3,6};
static inline void needplen(int n,int i) {
    while(alen[n]<i) {
      int j=++alen[n];
      assert(j<M);unsigned v=pairbits();
      a[n][j]=a[n][j-1]+(v&1)+(v>>1);
    }
}
static long out[S][N+1][D+1][F+1],hist[S][N+1][D+1][F+1],hs[S][N+1],ts[S][N+1];
static long orsum[S][N+1][D+1];
int main(int argc,char** argv){
    int reps=argc>1?atoi(argv[1]):250000;
    for(int j=0;j<S;j++)for(int k=dv[j];k<M;k++)g[j][0][k]=du[j];
    for(int z=0;z<reps;z++) {
      int K[N+1];K[N]=D;
      for(int n=N;n>=1;n--){
        alen[n]=0; e[n]=(pairbits()==0);
        for(int i=1;;i++){
           needplen(n,i);
           if(a[n][i]>n+du[S-1]+K[n]){
              K[n-1]=2*i-a[n][i]+e[n]; if(K[n-1]<D)K[n-1]=D;
              break;
           }
        }
        assert(K[n-1]<M);
      }
      for(int n=1;n<=N;n++){
        for(int j=0;j<S;j++) {
            int *q=g[j][n-1],*r=g[j][n],h=0;
            int sc[M];
            for(int i=0;i<alen[n];i++){
               sc[i]=q[e[n]+2*i-a[n][i]]-2*i;
               if(sc[i]>h)h=sc[i];
            }
            int m=K[n];
            for(int i=alen[n]-1;i>=0&&m>=0;i--)while(m>=h-sc[i])r[m--]=a[n][i];
            assert(m<0);
            hs[j][n]+=h;ts[j][n]+=r[0];
            for(int k=K[n];k>=0;k--)r[k]-=r[0];
            for(int k=1;k<=D;k++){
               int l=r[k],l0=g[0][n][k];
               assert(l<=F&&l0<=F);
               hist[j][n][k][l]++;
               for(int i=(l<l0?l:l0)+1;i<=(l<l0?l0:l);i++)out[j][n][k][i]++;
               orsum[j][n][k]+=l;
            }
        }
      }
    }
    for(int j=1;j<S;j++)for(int n=1;n<=N;n++){
       long worst=0;int wk=0,wi=0;
       double minZ=0;
       for(int k=1;k<=D;k++){
         int diff=0;
         for(int i=F;i>=1;i--){
           diff+=hist[j][n][k][i]-hist[0][n][k][i];
           double Z=(double)diff/sqrt(1.+out[j][n][k][i]);
           if(Z<minZ){minZ=Z;worst=diff;wk=k;wi=i;}
         }
       }
       printf("u %d v %d n %d minZ %7.2f k %d i %d deficit %.6f dH %.6f dA %.6f dg",du[j],dv[j],n,minZ,wk,wi,worst/(double)reps,(hs[j][n]-hs[0][n])/(double)reps,(ts[j][n]-ts[0][n])/(double)reps);
       for(int k=1;k<=D;k++)printf(" %.5f",(orsum[j][n][k]-orsum[0][n][k])/(double)reps);puts("");
    }
}
