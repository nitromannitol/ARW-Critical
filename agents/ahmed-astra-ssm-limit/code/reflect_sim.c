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
static unsigned char a[MAX+2];
static int st[MAX+5];
static int n,top;
static inline void give(int i,int *l,int *r){
    if(i==0){(*l)++; if((a[1]^=1)==0)st[top++]=1;}else if (i==n+1)(*r)++;
    else if((a[i]^=1)==0)st[top++]=i;
}
static void fire(int *l,int *r,long *size){
    while(top>0){
        int i=st[--top];unsigned b=pairbits();
        give(i+2*(b&1)-1,l,r);give(i+(b&2)-1,l,r);
        (*size)++;
    }
}
static void init(void){
    int l=0,r=0;
    long size=0;
    top=0;
    for(int i=1;i<=n;i++)a[i]=pairbits()&1;
    for(int i=1;i<=n;i++)if(!a[i]) st[top++]=i;
    int m=top; int aux[MAX];
    for(int i=0;i<m;i++)aux[i]=st[i];top=0;
    for(int i=0;i<m;i++)give(aux[i]+2*(pairbits()&1)-1,&l,&r);
    fire(&l,&r,&size);
}
int main(int argc,char **argv){
 long budget=atol(argv[1]);
 for(n=4;n<=2048;n*=2){
  long reps=budget/n;
  long topplings=0;
  double x[32]={0},t[32]={0},nil=0,full=0;
  init();
  for(long i=0;i<reps;i++){
    int l=0,r=0;
    give(n,&l,&r);fire(&l,&r,&topplings);
    nil+=l>0;
    int k=0;
    for(int j=1;j<=n;j*=2,k++){x[k]+=1-a[j];t[k]+=1-a[(j<n?j+1:j)];}
    int h=1;while(h<=n&&a[h])h++;
    full+=h-1;
  }
  printf("n %d it %ld first gap %.6f reach %.6f holes",n,reps,full/reps,nil/reps);
  for(int j=1,k=0;j<=n;j*=2,k++)printf(" %.6f",x[k]/reps);
  printf("\n");fflush(stdout);
 }
}
