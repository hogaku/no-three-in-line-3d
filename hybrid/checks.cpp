// Deliberately small, direct reference checks for cross.cpp.
#define HYBRID_TESTS
#include "cross.cpp"
#include <random>

namespace {
bool legal(const vector<int>&s,int n){
    for(int a:s)for(int b:s)for(int c:s) if(a<b&&b<c &&
        (a%n-b%n)*(a/n-c/n)==(a%n-c%n)*(a/n-b/n))return false;
    return true;
}
// Every 2n-1 / 2n point subset on 4x4 and 5x5, built by cell recursion.
// This does not know about row capacities or bitset pruning.
void rec(int first,int n,vector<int>&s,vector<Grid>& out){
    if(int(s.size())>=2*n-1){
        Grid g{};
        for(int p:s)g[p/n]|=1<<(p%n);
        out.push_back(g);
        if(int(s.size())==2*n)return;
    }
    for(int p=first;p<n*n;p++){
        s.push_back(p);
        if(legal(s,n))rec(p+1,n,s,out);
        s.pop_back();
    }
}
void tiny(int n){
    vector<int>s;
    vector<Grid>all,full;
    rec(0,n,s,all);
    for(auto &p:all){
        int cnt=0;
        for(auto r:p)cnt+=popcount(r);
        if(cnt==2*n)full.push_back(p);
    }
    sort(full.begin(),full.end());
    check(FullPlanes(n).enumerate(2)==full,"plane generation differs");
    auto e=make_unique<Engine>(n,full,1);
    mt19937 rng(1234);
    int pos=0,neg=0;
    for(int r=0;r<n;r++)for(int c=0;c<n;c++)
    for(int a=0;a<(1<<n);a++)if(popcount(unsigned(a))==2)
    for(int b=0;b<(1<<n);b++)if(popcount(unsigned(b))==2 && ((a>>c)&1)==((b>>r)&1)){
        vector<Grid> pool;
        for(auto &g:all)if(g[r]==a&&transform(g,n,1)[c]==b)pool.push_back(g);
        for(int j=0;j<40;j++){
            Bits deny{};
            for(int i=0;i<n*n;i++)if(rng()%40<unsigned(j))deny.add(i%n,i/n);
            bool ref=any_of(pool.begin(),pool.end(),[&](auto&g){
                for(int h=0;h<n;h++)if(g[h]&deny.row(h))return false;
                return true;
            });
            bool test=Engine::Near{*e,n}.run(deny,r,c,a,b);
            check(ref==test,"near-full oracle disagrees with point enumeration");
            pos+=ref;neg+=!ref;
        }
    }
    check(pos&&neg,"need positive and negative tests");
    cout<<"n="<<n<<" near-or-full="<<all.size()<<" full="<<full.size()<<" positive="<<pos<<" negative="<<neg<<" PASS"<<endl;
}
void twelve(){
    int n=12;
    vector<Grid> grids;
    ifstream in("../results/full-12.txt");string line;
    while(in>>line){
        Grid g{};
        for(int j=0;j<n;j++)g[j]=stoul(line.substr(j*3,3),nullptr,16);
        grids.push_back(g);
    }
    check(grids.size()==4348,"missing boards");
    auto e=make_unique<Engine>(n,grids,1);
    // Every line through every pair must contain exactly the other cells
    // listed by the 3D table. Count them independently using scaled coordinates.
    int count=0;
    for(int a=0;a<n*n*n;a++)for(int b=0;b<a;b++){
        const auto &l=e->lines[a*n*n*n+b];
        int p[3]={a/144,a/12%12,a%12},q[3]={b/144,b/12%12,b%12};
        int d=0;while(p[d]==q[d])++d;
        int hits=0;
        for(int v=0;v<n;v++)if(v!=p[d]&&v!=q[d]){
            int u[3];bool ok=true;
            for(int i=0;i<3;i++){
                int num=(v-p[d])*(q[i]-p[i]),den=q[d]-p[d];
                u[i]=p[i]+num/den;
                if(num%den||u[i]<0||u[i]>=n)ok=false;
            }
            if(!ok)continue;
            int id=1+256*u[0]+16*u[1]+u[2];++hits;
            check(find(begin(l.data),end(l.data),id)!=end(l.data),"missing third point");
        }
        check(int(find(begin(l.data),end(l.data),0)-begin(l.data))==hits,
            "extra third point");
        ++count;
    }
    cout<<"n=12 checked all "<<count<<" unordered point pairs PASS"<<endl;
    int ok=0;
    for(auto&g:grids){
        auto t=transform(g,12,1);
        int r=ok%12,c=(ok/12)%12;
        Bits deny;
        int removed=0;
        for(int i=0;i<12;i++)for(int j=0;j<12;j++){
            if(!((g[i]>>j)&1))deny.add(j,i);
            else if(!removed&&i!=r&&j!=c){deny.add(j,i);removed=1;}
        }
        check(removed&&Engine::Near{*e,n}.run(deny,r,c,g[r],t[c]),"rejected 23-cell witness");
        bool more=false;
        for(int i=0;i<n&&!more;i++)for(int j=0;j<n;j++)
            if(i!=r&&j!=c&&!(deny.row(i)&(1u<<j))){deny.add(j,i);more=true;break;}
        check(more&&!Engine::Near{*e,n}.run(deny,r,c,g[r],t[c]),"accepted 22-cell board");
        ok++;
    }
    cout<<"n=12 tested "<<ok<<" witnesses at 23 and "<<ok<<" controls at 22 PASS"<<endl;
}
}
int main()try{tiny(4);tiny(5);twelve();return 0;}
catch(const exception&e){cerr<<e.what()<<endl;return 1;}
