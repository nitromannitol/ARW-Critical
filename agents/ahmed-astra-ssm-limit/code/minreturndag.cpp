#include <iostream>
#include <vector>
#include <random>
#include <array>
#include <cmath>
#include <algorithm>
using namespace std;
mt19937_64 rng(21341);
int randpick(int n){return (rng()>>4)%n;}
const int S=8;
using V=array<int,S+2>;
int n,N=6;
int deg[S];
int P[S][12]; // x=n, cemetery=n+1
int K=100;
struct Stat{
 double a=0,b=0,w=0;
 void inc(double z){a+=z;b+=z*z;w++;}
 double score(){return a/sqrt(b+0.01);}
};
void eval(V h,int k,Stat stat[]) {
    int a[4][S+2]={};
    for(int i=0;i<n;i++){
        int r=randpick(2);
        a[0][i]=a[2][i]=max(h[i],0)+r;a[1][i]=a[3][i]=max(-h[i],0)+r;
    }
    a[2][0]++;a[3][0]++;
    for(int i=0;i<n;i++){
        int m=0;
        for(int j=0;j<4;j++)m=max(m,a[j][i]);
        for(int l=2;l<=m;l+=2){
            int r=P[i][randpick(deg[i])],s=P[i][randpick(deg[i])];
            for(int j=0;j<4;j++)if(a[j][i]>=l){a[j][r]++;a[j][s]++;}
        }
    }
    const int u=a[2][n]-a[0][n],v=a[3][n]-a[1][n],r=a[0][n]-a[1][n];
    for(int i=-k;i<=k;i++){
        int delta=min(r+i+u,v)-min(r+i,0);
        double inc=max(0,delta-2)-.5*(max(0,u-2)+max(0,v-2));
        stat[k+i].inc(inc);
    }
}
void show(int id,V h,int l,Stat &s){
    cout<<"idx "<<id<<" n "<<n<<" offset "<<l<<" h";
    for(int i=0;i<n;i++)cout<<" "<<h[i];
    cout<<" P";
    for(int i=0;i<n;i++){cout<<" ";for(int j=0;j<deg[i];j++)cout<<P[i][j];}
    cout<<" avg "<<s.a/s.w<<" z "<<s.score()<<" M "<<s.w<<endl;
}
int main(){
    double best=0;
    for(int id=0;id<50000;id++){
        n=randpick(5)+3;
        for(int i=0;i<n;i++){
            deg[i]=randpick(4)+1;
            for(int j=0;j<deg[i];j++)P[i][j]=randpick(n-i+(id%2))+i+1;
        }
        V h={};
        int l=randpick(5)+1;
        for(int j=0;j<l;j++)h[randpick(n)]+=randpick(2)?1:-1;
        int k=6;
        Stat s[13];
        for(int m=0;m<2500;m++)eval(h,k,s);
        double r=0;for(int j=0;j<13;j++)r=max(r,s[j].score());
        if(r>=2.25){
            for(int m=0;m<50000;m++)eval(h,k,s);
            for(int j=0;j<13;j++)if(s[j].score()>best){
                best=s[j].score();show(id,h,j-k,s[j]);}
            if(best>8)break;
        }
    }
}
