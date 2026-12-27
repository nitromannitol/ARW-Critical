// One-step verification at lambda=29/100, using 14 future levels.
// All probabilities in this calculation are bounded by integer operations.
// Usage: ./price_upper < prices.txt      (exit status 0 on strict success)
//        ./price_upper --write < prices.txt > next.txt
// --write computes the next distribution without requiring success.
// Compile as C++17 with unsigned 128-bit products and assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using Big=__uint128_t;
constexpr int K=14, n=20000, cap=8, margin=6, high=cap+margin;
constexpr int length=8, ages=cap+K+1;
constexpr int states=1+n*(cap+1)*ages;
constexpr U unit=U(1)<<46;
using List=array<int,K>;

vector<List> options;
vector<U> input, output;
unordered_map<U,int> number;
int ray=-1;
U index_of(const List& a){
    U key=0;
    for(int p:a){assert(0<=p && p<K);key=16*key+p;}
    return key;
}
void read_table(){
    U total=0;
    for(int i=0;i<n;++i){
        U w;List p{};
        cin>>w;
        for(int& x:p)cin>>x;
        assert(cin && w<=unit-total);
        total+=w;
        assert(*min_element(p.begin(),p.end())==0);
        assert(*max_element(p.begin(),p.end())==p.back());
        for(int j=1;j<K;++j)assert(p[j]<=p[j-1]+1);
        if(p.back()==K-1)ray=i;
        U key=index_of(p);
        assert(!number.count(key));
        options.push_back(p);
        number[key]=i;
        input.push_back(w);
    }
    assert(total==unit && ray>=0);
    output.resize(n);
}

// Compute the resulting normalized list from one offer, keeping K levels.
// 'f' is the price relative to the old minimum. 'drop' is a suffix length.
int append(int id,int f,int drop){
    List a=options[id], b{};
    int keep=K-drop;
    int top=f, count=0;
    for(int i=0;i<keep;++i)count+=(a[i]<=top);
    while(count+(top-f+1)<K){
        ++top;
        for(int i=0;i<keep;++i)count+=(a[i]==top);
    }
    assert(top<=a.back());
    int skip=count+(top-f+1)-K, j=0;
    int lo=min(0,f);
    for(int i=0;i<keep;++i){
        if(a[i]>top)continue;
        if(a[i]==top && skip>0){--skip;continue;}
        b[j++]=a[i]-lo;
    }
    for(int i=f;i<=top;++i)b[j++]=i-lo;
    assert(j==K && !skip);
    for(;;){
        auto it=number.find(index_of(b));
        if(it!=number.end())return it->second;
        int at=-1;
        for(int i=0;i<K-1;++i)if(b[i]>=b[i+1] && (at<0 || b[i]>b[at]))at=i;
        assert(at>=0 && b.back()<K-1);
        for(int i=at;i<K-1;++i)b[i]=b[i+1];
        ++b.back();
    }
}

// A partial list is indexed by its shape, absolute minimum and capped
// distance d. Codes are ordered by the maximum price still accepted. Code 0 is empty.
int start[cap+1][n], below[high+2];
vector<int> profile, older;
vector<vector<int>> marked;
// The partial minimum m lies between 0 and 8. An offer at f is
// accepted exactly up to min(m+6,m+max(shape)). The distance
// coordinate saturates at m+max(shape)+1.
void make_updates(){
    profile.resize(states);
    older.resize(states);
    int a=1;
    for(int h=0;h<=high;++h){
        below[h]=a;
        for(int i=0;i<n;++i){
            int m=h-min(margin,options[i].back());
            if(m<0 || m>cap)continue;
            start[m][i]=a;
            for(int d=0;d<ages;++d){
                profile[a]=i;
                older[a]=a+(d<m+options[i].back()+1);++a;
            }
        }
    }
    below[high+1]=a;
    assert(a==states);
    for(int f=0;f<=high;++f){
        marked.emplace_back(states,0);
        marked[f][0]=f<=cap?start[f][ray]:0;
    }
    for(int i=0;i<n;++i){
        // Cache the shape update, which depends on the relative price
        // and number of old labels lost, but not the absolute minimum.
        int ids[high+1][K+1]{};
        for(int m=0;m<=cap;++m){
            int h=m+options[i].back();
            for(int f=0;f<=min(m+margin,h);++f){
                int t=f-m;
                int *row=ids[t+cap];
                auto dest=marked[f].data()+start[m][i];
                for(int d=0;d<ages;++d){
                    int drop=clamp(h-d-f+1,0,K);
                    if(!row[drop])row[drop]=1+append(i,t,drop);
                    dest[d]=start[min(f,m)][row[drop]-1];
                }
            }
        }
    }
}

struct Sparse {
    vector<U> w;
    vector<int> active;
    Sparse():w(states,0){}
    void put(int code,U amount){
        if(!amount)return;
        if(!w[code])active.push_back(code);
        w[code]+=amount;
        assert(w[code]<=unit);
    }
    U get(int code){U a=w[code];w[code]=0;return a;}
};
struct Node{
    array<int,high+1> child{};
    int lowest=high+1;
    U fresh=0;
};
vector<Node> tree;
vector<Sparse> stage;
// Identical remaining strings belong to one node. Children pass
// their accumulated masses to a parent just once, using one buffer
// per suffix length and a single scratch buffer within each level.
void add_string(int i){
    int node=0;
    auto add=[&](int f){
        int dest=tree[node].child[f];
        if(!dest){
            dest=int(tree.size());
            tree[node].child[f]=dest;
            int b=min(f,tree[node].lowest);
            tree.emplace_back();
            tree.back().lowest=b;
        }
        node=dest;
    };
    for(int f=high;f>options[i].back();--f)add(f);
    for(int j=K-1;j>=0;--j)add(options[i][j]);
    tree[node].fresh+=input[i];
}
struct Work {int node, f, depth;};
vector<Work> jobs;
void schedule(int node,int f,int depth){
    for(int j=0;j<=high;++j){
        int v=tree[node].child[j];
        if(v)schedule(v,j,depth+1);
    }
    jobs.push_back({node,f,depth});
}
void visit(int node,int f,int depth,Sparse& right){
    Sparse& now=stage[depth];
    now.put(0,tree[node].fresh);
    int threshold=below[tree[node].lowest];
    if(!node){
        for(int k:now.active){
            U w=now.get(k);
            if(k)output[profile[k]]+=w;
        }
        now.active.clear();
        return;
    }
    Sparse& left=stage[depth-1];
    const int* change=marked[f].data();
    const int stop=below[f];
    for(int r=0;r<length && !now.active.empty();++r){
        for(int k:now.active){
            U w=now.get(k);
            if(k && k<threshold){
                output[profile[k]]+=w;
                continue;
            }
            if(!k && tree[node].lowest>cap)continue;
            if((k && k<stop) || (!k && f>cap)){
                // This level is ignored. In particular it gives no extra spacing.
                assert(r==0);left.put(k,w);continue;
            }
            int b=change[k];
            // On the eighth vertex, compress the remainder of the
            // level into a single bit with probability 29/79.
            if(r+1==length){
                if(b==k)left.put(k,w);
                else{left.put(k,w*50/79);left.put(b,w*29/79);}
            } else if(b==k){
                left.put(k,w/2);
                right.put(older[k],w/2);
            } else {
                U no=w*100/258, yes=w*29/258;
                left.put(k,no);left.put(b,yes);
                right.put(older[k],no);right.put(older[b],yes);
            }
        }
        now.active.clear();
        swap(now,right);
    }
    assert(now.active.empty() && right.active.empty());
}
U mean(int i){
    // Miss probability 50/79 per price level.
    U w=unit,cost=0;
    int count=0;
    for(int k=0;k<K;++k){
        int total=max(0,k-options[i].back());
        for(int f:options[i])total+=f<=k;
        for(;count<total;++count)w=(w*50+78)/79;
        cost+=w;
    }
    cost+=(w*50+28)/29;
    assert(cost<16*unit);
    return cost;
}
void save_table(){
    for(int i=0;i<n;++i){
        cout<<output[i];
        for(int f:options[i])cout<<" "<<f;
        cout<<"\n";
    }
}
int main(int argc,char**argv){
    bool write=argc==2 && string(argv[1])=="--write";
    if(argc>1 && !write)return 2;
    read_table();
    Big pay=0;
    for(int i=0;i<n;++i)pay+=Big(input[i])*mean(i);
    U price=U((pay+unit-1)/unit);
    cerr<<"Mean numerator "<<price<<", denominator "<<unit<<endl;
    make_updates();
    stage.resize(K+high+1);
    Sparse right;
    cerr<<"Partial states "<<states<<endl;
    tree.emplace_back();
    for(int i=0;i<n;++i)if(input[i])add_string(i);
    schedule(0,0,0);
    cerr<<"Nonempty suffixes "<<tree.size()-1<<endl;
    for(const auto& job:jobs)visit(job.node,job.f,job.depth,right);
    // Only lower bounds on non-ray probabilities were retained.
    // All missing mass can use the ray from a cheapest offer.
    U rem=unit;
    for(U w:output){assert(w<=rem);rem-=w;}
    output[ray]+=rem;
    U excess=0,weighted=0;
    for(int i=0;i<n;++i)if(output[i]>input[i]){
        excess+=output[i]-input[i];
        weighted+=(output[i]-input[i])*options[i].back();
    }
    cerr<<"Excess "<<excess<<", weighted "<<weighted<<", unassigned "<<rem<<endl;
    cerr<<"Mean plus weighted excess "<<price+weighted<<endl;
    if(write){save_table();return 0;}
    if(price+weighted>=unit)return 1;
    cout<<"Verified strict upper bound 29/100."<<endl;
    return 0;
}

