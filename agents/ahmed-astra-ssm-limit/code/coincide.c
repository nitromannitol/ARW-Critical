#define main endpoint_driver_main
#include "endpoint_sim.c"
#undef main
#include <string.h>
#include <assert.h>
static unsigned char *tape[MAX];
static int cap[MAX],runlen[MAX],used[MAX],saved[MAX];
static unsigned char backup[MAX];
static inline void replay(int pos,long *vol) {
    int l=0,r=0;give(pos,&l,&r);
    while(top>0){
        int i=st[--top];int m=used[i]++;
        if(m>=cap[i]){cap[i]=2*(cap[i]+5);tape[i]=realloc(tape[i],cap[i]);}
        if(m>=runlen[i]){tape[i][m]=pairbits();runlen[i]++;}
        int b=tape[i][m];give(i+(b&1)*2-1,&l,&r);give(i+(b&2)-1,&l,&r);
        ++*vol;
    }
}
int main(int argc,char**argv){
    long base=argc>1?atol(argv[1]):20000000;
    for(int k=2;k<=7;k++){
        n=4*(1<<k)-1;
        long reps=base/(1<<(2*(k-2)))+1024;
        int offset=(n+1)/4;
        long same[32]={0},cross[32]={0},opp[32]={0},vac[32]={0},evening[32]={0};
        init();double sigma=0,first=0;
        for(long it=0;it<reps;it++){
            int f=0;for(int i=offset;i<=3*offset;i++)f+=a[i];
            sigma+=f*f;first+=f;
            memcpy(backup,a,n+1);memset(runlen,0,(n+1)*sizeof(int));memset(used,0,(n+1)*sizeof(int));
            int i=offset;long mainvolume=0; replay(i,&mainvolume);
            memcpy(saved,used,(n+1)*sizeof(int));
            unsigned char next[MAX];memcpy(next,a,n+1);
            for(int j=0;j<=k+1;j++){
                int y=i+(1<<j);
                vac[j]+=!backup[y];
                if(!saved[y] || next[y] || !backup[y]){if(saved[y])cross[j]++; continue;}
                cross[j]++;opp[j]++;
                memcpy(a,backup,n+1);memset(used,0,(n+1)*sizeof(int));
                long volume=0;replay(y,&volume);
                if(volume==mainvolume && !memcmp(used,saved,(n+1)*sizeof(int))){
                    same[j]++;
                    if(j>0){
                        int p=(y+i)/2;
                        if(backup[p]&&!next[p]){
                            memcpy(a,backup,n+1);memset(used,0,(n+1)*sizeof(int));
                            volume=0;replay(p,&volume);
                            if(volume!=mainvolume||memcmp(used,saved,(n+1)*sizeof(int)))evening[j]++;
                        }
                    }
                }
            }
            memcpy(a,next,n+1);
        }
        printf("n=%d reps=%ld var=%.4f\n",n,reps,sigma/reps-first*first/(1.*reps*reps));
        for(int j=0;j<=k+1;j++)printf("%4d same %.6f cross %.6f opp %.6f ratio %.4f vacancy %.4f holes_within %ld/%ld\n",1<<j,same[j]*1./reps,cross[j]*1./reps,opp[j]*1./reps,same[j]*1./(opp[j]+!opp[j]),vac[j]*1./reps,evening[j],same[j]);fflush(stdout);
    }
}
