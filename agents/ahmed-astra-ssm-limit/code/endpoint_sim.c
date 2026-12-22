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
    if(i==0)(*l)++;else if (i==n+1)(*r)++;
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
int main(int argc,char**argv){
    long base=argc>=2?atol(argv[1]):200000000;
    for(int k=0;k<13;k++){
        n=(1<<k);
        long reps=base/n+10000,nb=0,weight=0,w2=0,p0=0,p1=0,p2=0,p3=0,cond1=0,cond2=0;
        long topplings=0;
        init();
        for(long i=0;i<reps;i++){
            int l=0,r=0;
            give(1,&l,&r);fire(&l,&r,&topplings);
            if(r>0){
                nb++;
                weight+=r;
                w2+=r*r;
                cond1+=a[n];cond2+=r*a[n];
            }
            p0+=a[n];p1+=a[n-1];p2+=a[(n+1)/2];p3+=a[(n+1)/2]*a[(n+1)/2+1];
        }
        double c=(n+1.)/reps;
        printf("%4d %9ld prob %.6f balance %.5f palm2 %.4f end %.6f %.6f mid %.6f %.6f cond %.5f %.5f top %.4f\n",n,nb,c*nb,c*weight,c*w2,(double)p0/reps,(double)p1/reps,(double)p2/reps,(double)p3/reps,(double)cond1/nb,(double)cond2/weight,2.*topplings/(n*reps));
        fflush(stdout);
    }
}
