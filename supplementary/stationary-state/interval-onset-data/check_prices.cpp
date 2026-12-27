// Independent integer audit of a proposed upper certificate at 29/100.
// Read 20000 weight and price rows from standard input. No external data,
// pseudorandomness or floating point in this calculation.
// g++ -std=c++17 -O3 -Wall -Wextra check_prices.cpp -o check_prices
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using Weight=uint64_t;
using Wide=__uint128_t;
constexpr Weight norm=Weight(1)<<46;
constexpr int N=20000, K=14, H=8, last=14;
using Prices=array<int,K>;

vector<Prices> P;
vector<Weight> prior,post;
unordered_map<Weight,int> number;
Weight key(const Prices& p){
    Weight r=0;
    for(int j=K-1;j>=0;--j){
        assert(0<=p[j] && p[j]<K);
        r=K*r+p[j];
    }
    return r;
}
int base=-1;
void read_rows(){
    Weight left=norm,w;
    Prices singleton;
    iota(singleton.begin(),singleton.end(),0);
    while(cin>>w){
        assert(P.size()<N && w<=left);
        left-=w;
        Prices p;
        for(int i=0;i<K;++i){
            cin>>p[i];assert(cin);
            if(i)assert(p[i]-p[i-1]<=1);
        }
        assert(*min_element(p.begin(),p.end())==0 && *max_element(p.begin(),p.end())==p.back());
        assert(!number.count(key(p)));
        if(p==singleton)base=P.size();
        number.emplace(key(p),int(P.size()));
        P.push_back(p);prior.push_back(w);
    }
    assert(P.size()==N && base!=-1 && !left);
    post.assign(N,0);
}

// Coarsen to the specified table, removing only a peak and extending
// the final sequence by one label.
int project(Prices p){
    for(int count=0;count<K;++count){
        auto it=number.find(key(p));
        if(it!=number.end())return it->second;
        int j=-1;
        for(int i=K-2;i>=0;--i)
            if(p[i+1]<=p[i] && (j==-1 || p[i]>=p[j]))j=i;
        assert(j!=-1);
        rotate(p.begin()+j,p.begin()+j+1,p.end());
        p[K-1]=p[K-2]+1;
    }
    abort();
}

// Prices are relative to the old minimum. The first new label is f.
// Construct all labels explicitly, then delete the most expensive,
// breaking ties by deleting the earliest one, until just K remain.
int select(int i,int retained,int f){
    array<pair<int,int>,2*K> a;
    for(int l=0;l<retained;++l)a[l]={P[i][l],-l};
    for(int l=0;l<K;++l)a[l+retained]={f+l,-(l+retained)};
    if(retained)nth_element(a.begin(),a.begin()+K,a.begin()+K+retained);
    sort(a.begin(),a.begin()+K,[](auto u,auto v){return u.second>v.second;});
    Prices out{};
    for(int l=0;l<K;++l)out[l]=a[l].first;
    int m=*min_element(out.begin(),out.end());
    assert(m==min(f,0) && -a[K-1].second>=retained);
    for(auto& x:out)x-=m;
    return project(out);
}

// Encode a nonempty partial list with its minimum and b = max(-1,h-d),
// where h is the current *absolute* last price and d is elapsed distance.
// Only valid b's are stored. Increasing distance decrements b down to -1.
struct State { int output, shift, ceiling; };
vector<State> states(1);
vector<array<int,H+1>> end_id(N);
vector<vector<int>> action;
void prepare(){
    for(int i=0;i<N;++i){
        for(int m=0;m<=H;++m){
            int h=m+P[i].back();
            for(int b=-1;b<=h;++b){
                int id=states.size();
                states.push_back({i,id-(b>=0),min(m+6,h)});
            }
            end_id[i][m]=int(states.size())-1;
        }
    }
    for(int f=0;f<=last;++f){
        action.emplace_back(states.size(),-1);
        if(f<=H)action.back()[0]=end_id[base][f];
    }
    for(int i=0;i<N;++i){
        // Reuse a shape calculation after translating all prices.
        array<array<int,K+1>,last+1> cache{};
        for(int m=0;m<=H;++m){
            int h=P[i].back()+m;
            for(int f=0;f<=min(m+6,h);++f){
                for(int b=-1;b<=h;++b){
                    int k=end_id[i][m]+b-h;
                    int retained=0;
                    // Old levels occupy the positions b-K+1 through b
                    // in the most conservative comparison, relative to
                    // the current position plus the bookkeeping offset.
                    for(int t=b-K+1;t<=b;++t)retained+=(t<f);
                    int& loc=cache[H+f-m][retained];
                    if(!loc)loc=select(i,retained,f-m)+1;
                    action[f][k]=end_id[loc-1][min(m,f)];
                }
            }
        }
    }
}

// A row's first K labels are followed by an increasing ray.
// Count how many are affordable at each cap from 0 to K-1.
Weight price_bound(Prices z){
    sort(z.begin(),z.end());
    vector<Weight> q(2*K,norm);
    for(int j=1;j<2*K;++j)q[j]=(q[j-1]*50+78)/79;
    Weight sum=0;
    int t=0;
    for(int cap=0;cap<K;++cap){
        t=upper_bound(z.begin(),z.end(),cap)-z.begin();
        t+=max(0,cap-z.back());
        sum+=q[t];
    }
    return sum+(50*q[t]+28)/29;
}

struct Buffer{
    vector<int> list;
    vector<Weight> data;
    Buffer():data(states.size()){}
    void add(int k,Weight v){
        if(!v)return;
        if(!data[k])list.push_back(k);
        assert(v<=norm-data[k]);
        data[k]+=v;
    }
};
void apply(Buffer& current,Buffer& next,Buffer& step,int f,int least){
    auto& mark=action[f];
    for(int pos=1;pos<=8 && !current.list.empty();++pos){
        for(int k:current.list){
            Weight w=current.data[k];current.data[k]=0;
            if(k && states[k].ceiling<least){
                post[states[k].output]+=w;
                continue;
            }
            if(mark[k]<0){
                // An ignored level, giving no credit for its width.
                next.add(k,w);continue;
            }
            if(pos==8){
                if(mark[k]==k)next.add(k,w);
                else{
                    next.add(k,(w*50)/79);
                    next.add(mark[k],(w*29)/79);
                }
            } else {
                int j=mark[k];
                // Combine the two mark values when they give the same
                // partial list and b, before rounding the direction choice.
                Weight a=j==k?w/2:w*100/258;
                next.add(k,a);step.add(states[k].shift,a);
                if(j!=k){
                    Weight b=w*29/258;
                    next.add(j,b);step.add(states[j].shift,b);
                }
            }
        }
        current.list.clear();
        swap(current,step);
    }
    assert(current.list.empty() && step.list.empty());
}

int main(){
    read_rows();
    Wide expense=0;
    vector<pair<vector<int>,int>> order;
    int longest=0;
    for(int i=0;i<N;++i){
        expense+=Wide(prior[i])*price_bound(P[i]);
        if(!prior[i])continue;
        vector<int> x;
        for(int f=last;f>P[i].back();--f)x.push_back(f);
        x.insert(x.end(),P[i].rbegin(),P[i].rend());
        longest=max(longest,int(x.size()));
        order.emplace_back(x,i);
    }
    sort(order.begin(),order.end());
    order.emplace_back(vector<int>{},0); // force every last suffix to finish
    Weight mean=Weight((expense+norm-1)/norm);
    prepare();
    Buffer extra;
    vector<Buffer> pending(longest+1);
    // Adjacent reversed price strings are processed in lexicographic
    // order. A suffix is processed once, just after its last occurrence.
    int count=0;
    for(int i=0;i+1<int(order.size());++i){
        const auto& a=order[i].first;
        const auto& b=order[i+1].first;
        int j=0;
        while(j<int(min(a.size(),b.size())) && a[j]==b[j])++j;
        pending[a.size()].add(0,prior[order[i].second]);
        for(int h=int(a.size());h>j;--h){
            int least=*min_element(a.begin(),a.begin()+h);
            apply(pending[h],pending[h-1],extra,a[h-1],least);
            ++count;
        }
    }
    for(int k:pending[0].list)
        if(k)post[states[k].output]+=pending[0].data[k];
    Weight left=norm;
    for(auto m:post){assert(m<=left);left-=m;}
    post[base]+=left;
    Weight correction=0,l1=0;
    for(int i=0;i<N;++i){
        Weight gain=max(post[i],prior[i])-prior[i];
        l1+=gain+(prior[i]-min(post[i],prior[i]));
        correction+=gain*(*max_element(P[i].begin(),P[i].end()));
    }
    assert(l1%2==0);
    cout<<"Partial states "<<states.size()<<", suffixes "<<count<<endl;
    cout<<"Mean "<<mean<<", half-L1 "<<l1/2<<", weighted "<<correction
        <<", adjusted "<<mean+correction<<" with denominator "<<norm<<endl;
    return mean+correction<norm?0:1;
}

