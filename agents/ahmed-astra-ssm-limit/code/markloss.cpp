#include <algorithm>
#include <iostream>
#include <vector>
#include <random>
#include <array>
#include <cstdlib>
#include <cmath>
using namespace std;
using A=array<int,40>;
mt19937_64 rng(734171);
uint64_t rr(){return rng();}
int n,L,x,den;
int nbr[40][16];
struct Jump {
  vector<int> row[40];
  void reset(){for(int i=0;i<n;++i)row[i].clear();}
  int step(int i,int t){
    auto &v=row[i];if((int)v.size()<=t)v.push_back(nbr[i][rr()%den]);return v[t];
  }
} arrows;
int run(A &pile,A &q,int cut){
 int out=0;
 while(true){
   bool done=true;
   for(int i=0;i<n;++i){
     while(i!=cut && pile[i]>=2){
       pile[i]-=2;done=false;
       for(int k=0;k<2;++k){
          int j=arrows.step(i,q[i]++); if(j==cut)++out;
          if(j>=0&&j!=cut) pile[j]++;
       }
     }
   }
   if(done)return out;
 }
}
struct Stat{
 double t=0,s=0; long long count=0;
 void add(double a){t+=a;s+=a*a;count++;}
 double mean(){return t/count;}
 double error(){return sqrt(max(0.,(s-t*t/count)/(count-1)/count));}
};
void sample(A h,int cut, Stat &actual,Stat &total,Stat &pos){
 A pile={},q={}; arrows.reset();
 // Stationary sampler start with independent fair phases from one supply at each vertex
 for(int i=0;i<n;++i) if(i!=cut){
    if(rr()&1)pile[i]++;else {int j=nbr[i][rr()%den];if(j>=0&&j!=cut)pile[j]++;}
 }
 run(pile,q,cut); arrows.reset(); A other=pile, a={},b={};
 for(int i=0;i<n;++i) if(i!=cut) {pile[i]+=max(0,h[i]);other[i]+=max(0,-h[i]);}
 int y=run(pile,a,cut),z=run(other,b,cut);
 if(cut<0){
  double t=abs(h[x]); for(int j=0;j<n;++j)for(int k=0;k<den;++k)if(nbr[j][k]==x)t+=abs(a[j]-b[j])/double(den);
  // incoming deterministic from balance
  int r=a[x]-b[x]+pile[x]-other[x];
  actual.add(abs(a[x]-b[x]));total.add(abs(a[x]-b[x])-t);pos.add(abs(a[x]-b[x])-abs(r));return;
 }
 actual.add(abs(h[x]+y-z));
 double t=abs(h[x]); for(int j=0;j<n;++j)for(int k=0;k<den;++k)if(nbr[j][k]==x)t+=abs(a[j]-b[j])/double(den);
 total.add(t); pos.add(max(0,h[x]+y-z));
}
int main(int argc,char**argv){
 int M=atoi(argv[1]); x=atoi(argv[2]); L=atoi(argv[3]); int d=atoi(argv[4]); den=atoi(argv[5]);n=1;
 for(int j=0;j<d;j++)n*=L; A h={};
 for(int i=0;i<n;i++){
   for(int a=0;a<den;++a)nbr[i][a]=-1;
   for(int j=0,r=1;j<d;j++,r*=L){if((i/r)%L>0)nbr[i][2*j]=i-r;if((i/r)%L<L-1)nbr[i][2*j+1]=i+r;}
   if(i+6<argc)h[i]=atoi(argv[6+i]);
 }
 double a[40]={},g[40]={};a[x]=1;
 for(int t=0;t<5000;t++) {
    double b[40]={};
    for(int i=0;i<n;++i){g[i]+=a[i]; for(int j=0;j<den;++j) if(nbr[i][j]>=0)b[nbr[i][j]]+=a[i]/den;}
    copy(b,b+n,a);
 }
 Stat full,loss,tot,tmp,zn,za;
 for(int s=0;s<M;s++){
  sample(h,-1,full,zn,za);sample(h,x,loss,tot,tmp);
 }
 cout<<L<<"^"<<d<<" x="<<x<<" den="<<den<<" h=";
 for(int j=0;j<n;++j)cout<<h[j]<<",";
 cout<<" full/G "<<full.mean()/g[x]<<" se "<<full.error()/g[x]<<" held "<<loss.mean()<<" se "<<loss.error()<<" sum "<<tot.mean()<<" se "<<tot.error()<<" diff "<<full.mean()/g[x]-loss.mean()<<" z "<<(full.mean()/g[x]-loss.mean())/hypot(full.error()/g[x],loss.error())<<" norm "<<zn.mean()<<" zn "<<(zn.mean()/zn.error())<<" arr "<<za.mean()<<" za "<<(za.mean()/za.error())<<" zsum "<<(full.mean()/g[x]-tot.mean())/hypot(full.error()/g[x],tot.error())<<"\n";
}
