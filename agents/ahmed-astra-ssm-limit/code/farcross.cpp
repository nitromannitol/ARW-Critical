#include <vector>
#include <iostream>
#include <cmath>
#include <cstdint>
using namespace std;
uint64_t st=123456;
uint64_t random64(){
 uint64_t x=(st+=0x9e3779b97f4a7c15ULL);
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;
 return x^(x>>31);
}
int coins(){
 static int t=0; static uint64_t y;
 if(!t){y=random64();t=32;}
 int x=y&3;y>>=2;--t;
 return (x&1)+(x>>1);
}
int main(){
 for(int n=1;n<=512;n*=2){
  int m=40000000/n+500000;
  vector<int> eta(n+2,0),stk(n+1,0);
  int q=0;long h=0,r=0,z=0,s=0,maxv=0;
  double av=0;
  for(int j=-1;j<m;j++){
   auto add=[&](int i,int c){
     eta[i]+=c;
     if(eta[i]>=2&&eta[i]-c<2&&i>0&&i<=n)stk[q++]=i;};
   if(j>=0)add(n,1);else for(int i=1;i<=n;i++)add((random64()&1)?i:i+((random64()&1)?1:-1),1);
   while(q){
     int i=stk[--q],k=eta[i]/2;
     eta[i]%=2;
     int a=0;for(int j=0;j<k;j++)a+=coins();
     add(i-1,a);add(i+1,2*k-a);
   }
   if(j>=0 && eta[0]){int u=eta[0];h++;z+=(u==1);s+=u*u;r+=u;maxv=max(maxv,(long)u);av+=eta[n+1];}
   eta[0]=eta[n+1]=0;
  }
  cout<<n<<" "<<h<<" "<<double(n+1)*h/m<<" "<<double(z)/h<<" "<<double(r)/h<<" "<<double(s)/r<<" "<<maxv<<" "<<av/h<<endl;
 }
}
