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
#include <assert.h>
#define N 200
#define M 4096
#define K 21
static int n,deg,nb[N][K],st[N][M],sz[N],h[N],s1[N],s2[N],p1[N],p2[N];
static inline int unif(int m){return ((rnd()>>32)*(size_t)m)>>32;}
static inline int jump(int i,int j){if(sz[i]<=j){assert(j<M);st[i][j]=nb[i][unif(deg)];sz[i]++;}return st[i][j];}
static void go(int x,int add,int *s,int *t){
    int a[N],z=0;
    for(int i=0;i<n;i++){s[i]=h[i]+(i==x?add:0);t[i]=0;if(s[i]>=2)a[z++]=i;}
    while(z>0){
        int i=a[--z];
        while(s[i]>=2){
            s[i]-=2;
            int q=jump(i,t[i]++),r=jump(i,t[i]++);
            if(q>=0&&++s[q]==2)a[z++]=q;
            if(r>=0&&++s[r]==2)a[z++]=r;
        }
    }
}
static double av[N],a2[N];
static void drive(int x,int u,int v,int *s,int *t){
    int a[N],z=0;
    for(int i=0;i<n;i++){s[i]=h[i]+(i==x)+(i==u)+(i==v);t[i]=0;if(s[i]>=2)a[z++]=i;}
    while(z>0){
        int i=a[--z];
        while(s[i]>=2){
            s[i]-=2;
            int q=jump(i,t[i]++),r=jump(i,t[i]++);
            if(q>=0&&++s[q]==2)a[z++]=q;
            if(r>=0&&++s[r]==2)a[z++]=r;
        }
    }
}
static void trial(int X,int Y,int B,int Z,int reps){
    for(int i=0;i<n;i++)av[i]=a2[i]=0;
    for(int b=-n*500;b<reps;b++){
        for(int i=0;i<n;i++)sz[i]=0;
        go(Y,B,s2,p2);drive(Z,X,X,s1,p1);
        int v[N]={0};
        for(int i=0;i<n;i++)v[i]=(p1[i]>p2[i]?p1[i]-p2[i]:0)*deg*deg;
        for(int a=0;a<deg;a++) for(int c=0;c<deg;c++){
           drive(Z,nb[X][a],nb[X][c],s1,p1);
           for(int i=0;i<n;i++)v[i]-=p1[i]>p2[i]?p1[i]-p2[i]:0;
        }
        if(b>=0){
            for(int i=0;i<n;i++){
                double w=1.*v[i]/(deg*deg);
                av[i]+=w;a2[i]+=w*w;
            }
        }
        go(unif(n),1,s1,p1);for(int i=0;i<n;i++)h[i]=s1[i];
    }
    for(int i=0;i<n;i++)if(i!=X){
        double u=av[i]/reps,sd=sqrt(fmax(a2[i]/reps-u*u,0)/reps);
        if(u>3.5*sd || ldiv(reps,7).rem==1)printf("n%d X%d Y%d B%d Z%d w%d  %+.6f %+.1f\n",n,X,Y,B,Z,i,u,sd>0?u/sd:0);
    }
    fflush(stdout);
}
int main(int argc,char**argv){
    int reps=argc>=2?atoi(argv[1]):250000;
    for(int d=1;d<=2;d++)for(int l=3;l<=(d==1?6:3);l++) {
        deg=2*d;n=(d==1?l:l*l);
        for(int i=0;i<n;i++){
            nb[i][0]=i%l?i-1:-1;nb[i][1]=(i+1)%l?i+1:-1;
            nb[i][2]=i>=l?i-l:-1;nb[i][3]=i+l<n?i+l:-1;
        }
        for(int x=0;x<=(n-1)/2;x++)for(int y=0;y<n;y++)if(y!=x){
           trial(x,y,1,-1,reps);trial(x,y,2,-1,reps);
           if(d==1)for(int z=0;z<n;z++)if(z!=y)trial(x,y,1,z,reps);
        }
        printf("done %d\n",n);fflush(stdout);
    }
}
