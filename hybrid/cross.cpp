// Upper bounds on ordinary, non-periodic n^3 grids, 4 <= n <= 12.
// Based on the three-direction argument of Lee / ArtificialZeng (record 016)
// and our prior full-board catalog and intersection signatures.
// No compiled code or plane data from the external draft is needed.
#include "../triples.hpp"
#include <memory>
using namespace cube;

namespace {
struct Board {
    Bits b;
    int row[N]{},col[N]{};
    int sig[2][N]{};
    int cells[2*N]{};
};
struct Block3 {
    Bits banned[3][N];
    void mark(unsigned v) {
        int x=v>>8,y=v/16%16,z=v%16;
        banned[0][x].add(z,y);
        banned[1][y].add(z,x);
        banned[2][z].add(y,x);
    }
};
struct Others { unsigned short data[N]{}; }; // 1 + packed xyz, terminated by 0
struct Stats {
    U consistent=0,center=0,valid=0,nearCalls=0,nearPass=0,left=0;
    U deferred=0,retries=0;
    U stage[4]{};
    U restored=0,restoredValid=0;
    int example[6]{};
};
struct Layer {
    int h,score;
};
struct Engine {
    int n,m,stop;
    unsigned mask;
    vector<Board> board;
    vector<Others> lines;
    Bits ban[N*N][N*N]{};
    vector<int> slice[N][P];
    // For each pair of row and column positions, look up full boards
    // that have exactly the two requested signatures there.
    vector<vector<int>> cross;
    vector<vector<Bits>> allowed;
    void loadNear(const string& path,int threads){
        check(n==12 && endian::native==endian::little,"23-point input requires little endian and side 12");
        ifstream in(path,ios::binary|ios::ate);
        check(in&&in.tellg()==7978804*24,"wrong size for binary catalog");
        struct Entry {Grid rows,cols;};
        vector<Entry> data(7978804);
        in.seekg(0);
        for(auto &a:data){
            in.read(reinterpret_cast<char*>(a.rows.data()),24);
            for(int i=0;i<n;i++){
                check(a.rows[i]<=mask,"bad catalog row");
                for(unsigned s=a.rows[i];s;s&=s-1)a.cols[countr_zero(s)]|=1<<i;
            }
        }
        check(bool(in),"read error");
        allowed.resize(cross.size());
        vector<pair<int,int>> keys;
        for(int r=0;r<6;r++)for(int c=r;c<6;c++)keys.emplace_back(r,c);
        workers(threads,int(keys.size()),[&](int,int t){
            auto [r,c]=keys[t];
            for(auto &a:data){
                int u=a.rows[r],v=a.cols[c];
                if(popcount(unsigned(u))!=2||popcount(unsigned(v))!=2)continue;
                Bits x{};
                for(int j=0;j<12;j++)x.w[j/4]|=U(a.rows[j])<<(16*(j%4));
                allowed[key(r,c,code[u],code[v])].push_back(x);
            }
        });
    }
    vector<array<int,2*N>> xy[3];
    int code[1<<N]{};
    int id(int x,int y,int z) const {return (x*n+y)*n+z;}
    int key(int i,int j,int a,int b) const {return ((i*n+j)*P+a)*P+b;}
    const int* points(int axis,int h,int b)const {return xy[axis][h*m+b].data();}
    Engine(int side,const vector<Grid>& full,int extra):n(side),m(int(full.size())),stop(extra),
        mask((1u<<n)-1),board(m),cross(n*n*P*P) {
        int rank=0;
        for(unsigned p=0;p<=mask;p++) if(popcount(p)==2)code[p]=rank++;
        for(int d=0;d<3;d++)xy[d].resize(n*m);
        for(int i=0;i<m;i++){
            auto &a=board[i];auto t=transform(full[i],n,1);
            int q=0;
            for(int r=0;r<n;r++){
                a.row[r]=full[i][r];a.col[r]=t[r];
                a.sig[0][r]=code[a.row[r]];a.sig[1][r]=code[a.col[r]];
                slice[r][a.sig[0][r]].push_back(i);
                for(int c=0;c<n;c++)if((a.row[r]>>c)&1){
                    a.cells[q]=r*n+c;a.b.add(c,r);
                    for(int h=0;h<n;h++){
                        xy[0][h*m+i][q]=id(h,r,c);
                        xy[1][h*m+i][q]=id(r,h,c);
                        xy[2][h*m+i][q]=id(r,c,h);
                    }
                    q++;
                }
            }
            check(q==2*n,"bad board cardinality");
            for(int r=0;r<n;r++)for(int c=0;c<n;c++)
                cross[key(r,c,a.sig[0][r],a.sig[1][c])].push_back(i);
        }
        for(int a=0;a<n*n;a++)for(int b=0;b<a;b++)for(int c=0;c<n*n;c++){
            if(c==a||c==b)continue;
            if((a/n-c/n)*(b%n-c%n)==(b/n-c/n)*(a%n-c%n)){
                ban[a][b].add(c%n,c/n);ban[b][a].add(c%n,c/n);
            }
        }
        int v=n*n*n;
        lines.resize(v*v);
        for(int a=0;a<v;a++)for(int b=0;b<a;b++){
            int x=a/(n*n),y=a/n%n,z=a%n;
            int dx=b/(n*n)-x,dy=b/n%n-y,dz=b%n-z;
            int g=gcd(gcd(dx,dy),dz);
            auto &out=lines[a*v+b];
            int count=0;
            for(int k=1-n;k<n;k++)if(k&&k!=g){
                int i=x+k*(dx/g),j=y+k*(dy/g),l=z+k*(dz/g);
                if(min({i,j,l})>=0&&max({i,j,l})<n)
                    out.data[count++]=static_cast<unsigned short>(1+256*i+16*j+l);
            }
            lines[b*v+a]=out;
        }
    }
    // For two fixed planes, all cells on a line through one point of
    // each (apart from the pair itself) are forbidden. Shared cells
    // are harmless: the line of such a pair stays in a fixed plane.
    void impose(Block3 &dst,const int* a,const int* b) const {
        for(int i=0;i<2*n;i++){
            auto row=lines.data()+a[i]*n*n*n;
            for(int j=0;j<2*n;j++){
                const auto &l=row[b[j]];
                for(int k=0;l.data[k];k++)dst.mark(l.data[k]-1);
            }
        }
    }
    static bool overlap(const Bits&a,const Bits&b){
        return ((a.w[0]&b.w[0])|(a.w[1]&b.w[1])|(a.w[2]&b.w[2]))!=0;
    }
    // Fill a single layer up to 2n-1. Its two intersecting lines are fixed.
    // In the remaining rows there is a total allowance of one empty
    // slot (two points per row). Slots occupied on the fixed column count.
    struct Near {
        const Engine& e;
        int n;
        int taken[2*N]{};
        unsigned filled[N]{};
        int budget=-1;
        bool solve(unsigned rows,Bits free,int used,int slack){
            // On exhaustion KEEP the larger cap. A truncated DFS can
            // never supply evidence for an exclusion.
            if(budget==0)return true;
            if(budget>0)--budget;
            if(!rows)return used>=2*n-1;
            unsigned once=0,twice=0;
            int best=1000,r=-1,def=0;
            for(int i=0;i<n;i++){
                unsigned f=filled[i];
                if(rows&(1u<<i)){
                    unsigned avail=free.row(i);
                    int k=popcount(avail),want=2-popcount(f);
                    def+=max(0,want-k);
                    if(def>slack)return false;
                    int cost=want==2?k*(k-1)/2:k;
                    if(cost<best){r=i;best=cost;}
                    f|=avail;
                }
                twice|=once&f;once|=f;
            }
            if(popcount(once)+popcount(twice)<2*n-1)return false;
            const unsigned rest=rows^(1u<<r),orig=filled[r],opts=free.row(r);
            const int need=2-popcount(orig);
            auto place=[&](unsigned bits,int shortfall){
                Bits next=free;
                int idx=used;
                for(unsigned t=bits;t;t&=t-1){
                    int p=r*n+countr_zero(t);
                    taken[idx++]=p;
                    // Two new cells in the same row cannot forbid anything
                    // in another row by themselves.
                    for(int j=0;j<used;j++)next.remove(e.ban[p][taken[j]]);
                }
                filled[r]=orig|bits;
                bool good=solve(rest,next,idx,slack-shortfall);
                filled[r]=orig;
                return good;
            };
            if(need==2)for(unsigned a=opts;a;a&=a-1)
                for(unsigned b=a&(a-1);b;b&=b-1)
                    if(place((a&-a)|(b&-b),0))return true;
            if(need==1||slack)for(unsigned a=opts;a;a&=a-1)
                if(place(a&-a,need-1))return true;
            return need==1&&slack&&place(0,1);
        }
        bool run(const Bits&deny,int r,int c,int row,int col){
            int k=0;Bits free;
            for(int y=0;y<n;y++){
                filled[y]=(y==r?unsigned(row):(((col>>y)&1u)<<c));
                if(deny.row(y)&filled[y])return false;
                for(unsigned t=filled[y];t;t&=t-1)taken[k++]=y*n+countr_zero(t);
                unsigned can=e.mask&~deny.row(y)&~(1u<<c);
                if(y!=r)free.w[y/4]|=U(can)<<(16*(y%4));
            }
            for(int i=0;i<k;i++)for(int j=0;j<i;j++)free.remove(e.ban[taken[i]][taken[j]]);
            return solve(e.mask^(1u<<r),free,k,1);
        }
    };
    // how many full and near-full sections remain possible in one direction?
    // A necessary condition for 2n^2-n+d is f-b >= d, counting full-capable
    // layers f (including the fixed one), and layers of capacity <=2n-2 b.
    bool impossible(const Bits* deny,int h,int r,int c,const int* row,
                    const int* col, Stats& st,int budget,bool central=false)const{
        int f=1,k=0;
        Layer candidates[N];
        for(int j=0;j<n;j++)if(j!=h){
            const auto &v=cross[key(r,c,code[row[j]],code[col[j]])];
            bool full=false;
            // We may choose a fixed section as close to the centre as
            // possible on its own axis. Other full ones can tie with it.
            if(!central||min(j,n-1-j)<=h)
                for(int b:v)if(!overlap(deny[j],board[b].b)){full=true;break;}
            if(full)f++;
            else candidates[k++]={j,popcount(deny[j].w[0])+popcount(deny[j].w[1])+popcount(deny[j].w[2])};
        }
        if(f<stop)return true;
        for(int i=0;i<k;i++){
            for(int j=i+1;j<k;j++)if(candidates[j].score>candidates[i].score)swap(candidates[i],candidates[j]);
            int j=candidates[i].h;
            ++st.nearCalls;
            if(!allowed.empty()&&!central){
                auto &list=allowed[key(r,c,code[row[j]],code[col[j]])];
                if(any_of(list.begin(),list.end(),[&](auto& b){return !overlap(deny[j],b);}))++st.nearPass;
                else if(--f<stop)return true;
                continue;
            }
            Near solver{*this,n};
            solver.budget=budget;
            if(solver.run(deny[j],r,c,row[j],col[j])){
                if(solver.budget==0)++st.deferred;
                else ++st.nearPass;
            }
            else if(--f<stop)return true;
        }
        return false;
    }
    void job(int x,int y,int index,Stats& st) const{
        int half=(n-1)/2;
        auto &A=board[index];const int* ap=points(0,x,index);
        for(int ib:slice[x][A.sig[0][y]]){
            auto &B=board[ib];const int* bp=points(1,y,ib);
            Block3 base{};
            impose(base,ap,bp);
            for(int z=y;z<=half;z++){
                U weight=U(1+(x*2!=n-1))*(1+(y*2!=n-1))*(1+(z*2!=n-1))*
                    (x==z?1:(x==y||y==z?3:6));
                const auto &choices=cross[key(x,y,A.sig[1][z],B.sig[1][z])];
                for(int ic:choices){
                    auto &C=board[ic];
                    ++st.consistent;st.center+=((A.row[y]>>z)&1);
                    st.restored+=weight;
                    if(overlap(base.banned[2][z],C.b))continue;
                    ++st.valid;st.restoredValid+=weight;
                    const int* cp=points(2,z,ic);
                    Block3 all=base;
                    impose(all,cp,ap);impose(all,cp,bp);
                    auto ruledOut=[&](int budget){
                        if(impossible(all.banned[2],z,x,y,A.col,B.col,st,budget)){++st.stage[2];return true;}
                        if(impossible(all.banned[1],y,x,z,A.row,C.col,st,budget)){++st.stage[1];return true;}
                        if(impossible(all.banned[0],x,y,z,B.row,C.row,st,budget)){++st.stage[0];return true;}
                        return false;
                    };
                    #ifndef EXACT_ONLY
                    if(allowed.empty()){
                        if(ruledOut(96))continue;
                        ++st.retries;
                    }
                    #endif
                    if(ruledOut(-1))continue;
                    // The few tuples which pass the unrestricted test must
                    // also work with the closest-to-centre convention.
                    // Use direct search here even if a table was available.
                    if(impossible(all.banned[2],z,x,y,A.col,B.col,st,-1,true)||
                       impossible(all.banned[1],y,x,z,A.row,C.col,st,-1,true)||
                       impossible(all.banned[0],x,y,z,B.row,C.row,st,-1,true)){
                        ++st.stage[3];continue;
                    }
                    if(!st.left++){
                        int w[]={x,y,z,index,ib,ic};
                        copy(w,w+6,st.example);
                    }
                }
            }
        }
    }
};
}

#ifndef HYBRID_TESTS
int main(int argc,char**argv)try{
    if(argc!=5&&argc!=6)throw runtime_error("usage: cross SIDE EXTRA THREADS CATALOG (or - to generate) [NEAR.bin]");
    int n=stoi(argv[1]),extra=stoi(argv[2]),threads=stoi(argv[3]);
    check(4<=n&&n<=12&&1<=extra&&extra<=n&&threads>0,"bad CLI");
    auto start=Clock::now();
    vector<Grid> grids;
    if(string(argv[4])=="-")grids=FullPlanes(n).enumerate(threads);
    else {
        ifstream in(argv[4]);check(bool(in),"open catalog");
        string line;
        while(in>>line){
            check(int(line.size())==n*3,"row encoding");
            Grid g{};
            for(int r=0;r<n;r++)g[r]=uint16_t(stoul(line.substr(r*3,3),nullptr,16));
            grids.push_back(g);
        }
    }
    int sizes[]={0,0,0,0,0,0,0,0,380,368,1135,1120,4348};
    if(n>=8)check(int(grids.size())==sizes[n],"wrong catalog size");
    else check(string(argv[4])=="-","generate catalogs for small tests");
    check(!grids.empty()&&is_sorted(grids.begin(),grids.end())&&
        adjacent_find(grids.begin(),grids.end())==grids.end(),"catalog not sorted and unique");
    (void)representatives(grids,n);
    auto e=make_unique<Engine>(n,grids,extra);
    if(argc==6)e->loadNear(argv[5],threads);
    int h=(n-1)/2,k=0;
    vector<array<int,2>> tasks;
    for(int x=0;x<=h;x++)for(int y=x;y<=h;y++)tasks.push_back({x,y});
    vector<Stats> data(threads*tasks.size());
    cout<<"n="<<n<<" target="<<n*(2*n-1)+extra<<" threads="<<threads<<" planes="<<grids.size()
        <<" catalog="<<(string(argv[4])=="-"?"regenerated":"input")
        <<" near="<<(argc==6?"table":"search")<<endl;
    atomic<int> finished{0};
    workers(threads,int(tasks.size())*e->m,[&](int tid,int j){
        int t=j/e->m;
        e->job(tasks[t][0],tasks[t][1],j%e->m,data[tid*tasks.size()+t]);
        if(++finished%e->m==0&&n==12)cerr<<"Processed "<<finished.load()/e->m<<" / "<<tasks.size()<<" blocks\n";
    });
    auto merge=[](Stats&a,const Stats&b){
        a.consistent+=b.consistent;a.center+=b.center;a.valid+=b.valid;
        a.nearCalls+=b.nearCalls;a.nearPass+=b.nearPass;
        a.deferred+=b.deferred;a.retries+=b.retries;
        a.restored+=b.restored;a.restoredValid+=b.restoredValid;
        for(int i=0;i<4;i++)a.stage[i]+=b.stage[i];
        if(!a.left&&b.left)copy(b.example,b.example+6,a.example);
        a.left+=b.left;
    };
    Stats tot{};
    for(auto [x,y]:tasks){
        Stats part{};
        for(int tid=0;tid<threads;tid++)merge(part,data[tid*tasks.size()+k]);
        cout<<"x="<<x<<" y="<<y<<" matched="<<part.consistent<<" valid="<<part.valid<<" unresolved="<<part.left<<"\n";
        merge(tot,part);++k;
    }
    check(tot.valid==tot.stage[0]+tot.stage[1]+tot.stage[2]+tot.stage[3]+tot.left,"incomplete accounting");
    if(n==12)check(tot.consistent==46349713&&tot.center==18034537&&tot.restored==1283531520,
                   "intersection totals differ from independent counts");
    cout<<"matched="<<tot.consistent<<" center="<<tot.center<<" valid="<<tot.valid
        <<" weighted_matched="<<tot.restored<<" weighted_valid="<<tot.restoredValid
        <<" pruned_z="<<tot.stage[2]<<" pruned_y="<<tot.stage[1]<<" pruned_x="<<tot.stage[0]
        <<" pruned_central="<<tot.stage[3]
        <<" near_calls="<<tot.nearCalls<<" near_pass="<<tot.nearPass<<" deferred="<<tot.deferred
        <<" retries="<<tot.retries<<" unresolved="<<tot.left<<endl;
    if(tot.left){
        cout<<"INCONCLUSIVE first example (x,y,z,A,B,C):";
        for(int v:tot.example)cout<<" "<<v;
        cout<<endl;
    }else cout<<"PASS a("<<n<<") <= "<<n*(2*n-1)+extra-1<<endl;
    cout<<"seconds="<<chrono::duration<double>(Clock::now()-start).count()<<endl;
    return tot.left?2:0;
}catch(const exception& ex){cerr<<ex.what()<<endl;return 1;}
#endif
