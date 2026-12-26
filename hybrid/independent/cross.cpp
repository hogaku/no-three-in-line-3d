// C++20. Input: sorted catalog or any permutation, 12 three-hex-digit rows per line.
#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Keep assertions enabled for this finite check
#endif
static_assert(endian::native==endian::little);
constexpr int N=12,P=N*N,Q=N*P;
using R=unsigned;
using Rows=array<unsigned short,N>;
struct Board {
 Rows r{},c{};
 unsigned char xy[24]{};
};
vector<Board> cat;
int rid[4096],first=0;
struct Bits {
 uint64_t w[3]{};
 void set(int p) {w[p/64]|=1ull<<(p%64);}
 R row(int i)const{return (w[i/4]>>(16*(i%4)))&4095;}
 void trim(const Bits& v){for(int j=0;j<3;j++)w[j]&=~v.w[j];}
 bool hits(const Bits& v)const{return (w[0]&v.w[0])||(w[1]&v.w[1])||(w[2]&v.w[2]);}
};
int at[P]; // position in packed planes (padded to 16)
vector<Bits> packed;
Bits lines[P][P];
struct Targets {unsigned short count=0,d[10];};
Targets banned[Q][Q]; // third points on a 3D line
using Cloud=array<Bits,N>;
inline int delta(int a,int b,int t,int d) {return a+t*((b-a)/d);}
void prep(){
 for(int p=0;p<P;p++)at[p]=p/N*16+p%N;
 for(int a=0;a<Q;a++)for(int b=0;b<Q;b++)if(a!=b){
  int x=a/P,y=a/N%N,z=a%N,X=b/P,Y=b/N%N,Z=b%N;
  int d=gcd(gcd(X-x,Y-y),Z-z);
  for(int t=1-N;t<N;t++)if(t!=0&&t!=d){
   unsigned i=delta(x,X,t,d),j=delta(y,Y,t,d),k=delta(z,Z,t,d);
   if(max({i,j,k})>=N)continue;
   auto&v=banned[a][b];assert(v.count<10);v.d[v.count++]=i*P+j*N+k;
   if(!x&&!X)lines[a][b].set(at[j*N+k]);
  }
 }
 for(int i=0;i<4096;i++)if(popcount((unsigned)i)==2)rid[i]=first++;
 assert(first==66);
 string s;
 while(cin>>s){
  assert(s.size()==36);Board b;Bits mask;
  int h=0;
  for(int i=0;i<N;i++){
   b.r[i]=stoi(s.substr(i*3,3),nullptr,16);
   assert(popcount(b.r[i])==2);
   for(int j=0;j<N;j++)if((b.r[i]>>j)&1){
    b.c[j]|=1<<i;b.xy[h++]=i*N+j;mask.set(at[i*N+j]);
   }
  }
  for(auto r:b.c)assert(popcount(r)==2);
  cat.push_back(b);packed.push_back(mask);
 }
 assert(cat.size()==4348);
}
struct Near{
 int p[24],budget;
 R singles;
 // Complete to 23 points: one row short, others exactly two.
 // If the visit limit fires, give the candidate the benefit of the doubt.
 bool dfs(R rem,int need,Bits free,bool slack){
  if(!rem||--budget<=0)return true;
  int best=N*N+1,which=-1;
  R seen=0,twice=0;
  for(R m=rem;m;m&=m-1){
   int i=countr_zero(m);
   R f=free.row(i);
   int k=popcount(f);
   bool one=singles>>i&1;
   if(k+int(one)+int(slack)<2)return false;
   int score=one?k*3+2:k*(k-1);
   if(score<best)best=score,which=i;
   twice|=seen&f;seen|=f;
  }
  for(int i=0;i<need;i++){
   R f=1u<<(p[i]%N);twice|=seen&f;seen|=f;
  }
  if(popcount(seen)+popcount(twice)<23)return false;
  rem^=1<<which;
  bool one=singles>>which&1;
  for(R m=free.row(which);m;m&=m-1){
   int a=which*N+countr_zero(m);
   p[need]=a;Bits fa=free;
   for(int i=0;i<need;i++)fa.trim(lines[a][p[i]]);
   if(one){
    if(dfs(rem,need+1,fa,slack))return true;
    continue;
   }
   for(R l=m&(m-1)&fa.row(which);l;l&=l-1){
    int b=which*N+countr_zero(l);p[need+1]=b;
    Bits fb=fa;for(int i=0;i<=need;i++)fb.trim(lines[b][p[i]]);
    if(dfs(rem,need+2,fb,slack))return true;
   }
   if(slack&&dfs(rem,need+1,fa,false))return true;
  }
  return one&&slack&&dfs(rem,need,free,false);
 }
 bool possible(int x,int y,R row,R col,const Bits&ban){
  int n=0;R rem=4095^(1<<x); Bits free; for(auto &v:free.w)v=~0ull;
  free.trim(ban);
  for(R r=row;r;r&=r-1)p[n++]=x*N+countr_zero(r);
  for(R c=col&rem;c;c&=c-1)p[n++]=N*countr_zero(c)+y;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)free.trim(lines[p[i]][p[j]]);
  // Each prescribed row and column has two points.  Rows crossing
  // the fixed column contain one required point already.
  Bits excluded;for(int i=0;i<n;i++)excluded.set(at[p[i]]);
  free.trim(excluded);
  singles=col&rem;
  budget=10000000;
  return dfs(rem,n,free,true);
 }
};
inline void add(Cloud &f,int a,int b){
 const Targets&t=banned[a][b];
 for(int i=0;i<t.count;i++)f[t.d[i]/P].set(at[t.d[i]%P]);
}
struct Stats {
 long long pairs=0,consistent=0,valid=0,near=0,survive[8]{};
 void combine(const Stats&s) {
  pairs+=s.pairs;consistent+=s.consistent;valid+=s.valid;near+=s.near;
  for(int i=0;i<8;i++)survive[i]+=s.survive[i];
 }
};
#pragma omp declare reduction(+: Stats: omp_out.combine(omp_in)) initializer(omp_priv=Stats{})
vector<int> index2[6][6][66*66];
int cutoff=2;
struct Raw {Rows r,c;};
vector<Raw> db;
vector<Bits> almost[66*66];
void load(const char* name){
 for(int i=0;i<4096;i++)if(popcount((unsigned)i)!=2)rid[i]=-1;
 ifstream f(name,ios::binary);
 Raw b{};
 db.reserve(7978804);
 while(f.read((char*)&b.r,sizeof(Rows))){
  b.c.fill(0);int total=0;
  for(int i=0;i<12;i++){
   assert(b.r[i]<4096&&popcount(b.r[i])<=2);
   for(R m=b.r[i];m;m&=m-1)b.c[countr_zero(m)]|=1<<i,total++;
  }
  assert(total==23);
  db.push_back(b);
 }
 assert(db.size()==7978804 && f.eof() && !f.gcount());
}
void reindex(int x,int y){
 for(auto&b:almost)b.clear();
 for(auto&v:db){
  int r=rid[v.r[x]],c=rid[v.c[y]];
  if(r<0||c<0)continue;
  Bits b;
  static_assert(sizeof b==sizeof v.r);
  memcpy(b.w,v.r.data(),sizeof b);
  almost[r*66+c].push_back(b);
 }
}
inline bool compatibleX(const Cloud&g,int x,int q){
 for(int z=0;z<N;z++)if(g[z].row(x)&cat[q].c[z])return false;
 return true;
}
inline bool compatibleY(const Cloud&g,int y,int q){
 for(int p:cat[q].xy)if((g[p%N].row(p/N)>>y)&1)return false;
 return true;
}
struct Task {
 int x,y;
 vector<int> keys[66*66],by[66];
 void init(int a,int b){
  x=a;y=b;
  for(int i=0;i<(int)cat.size();i++){
   keys[rid[cat[i].r[x]]*66+rid[cat[i].c[y]]].push_back(i);
   by[rid[cat[i].r[x]]].push_back(i);
  }
 }
 void test(int j,Stats&s)const{
  auto &a=cat[j];
  int A[24],na=0;
  for(auto p:a.xy)if(p/N!=y)A[na++]=(p%N)*P+x*N+p/N;
  for(int k:by[rid[a.r[y]]]){
   auto &b=cat[k];s.pairs++;
   auto fetch=[&](int z)->const vector<int>&{return keys[rid[a.c[z]]*66+rid[b.c[z]]];};
   bool active=false;
   for(int z=y;z<6;z++)if(!fetch(z).empty()){active=true;break;}
   if(!active)continue;
   int B[24],nb=0;
   for(auto p:b.xy)if(p/N!=x)B[nb++]=(p%N)*P+(p/N)*N+y;
   Cloud f{};
   for(int u=0;u<na;u++)for(int v=0;v<nb;v++)add(f,A[u],B[v]);
   for(int z=y;z<6;z++)for(int c:fetch(z)){
    s.consistent++;
    if(f[z].hits(packed[c]))continue;
    s.valid++;
    // Choose the most central full plane in each direction, reflecting
    // each coordinate if required. Hence another full plane on that axis
    // is possible only at distances from the boundary <= that of the anchor.
    auto admissible=[](int i,int h){return i!=h&&min(i,N-1-i)<=h;};
    auto getX=[&](int i)->const vector<int>&{return index2[y][z][rid[b.r[i]]*66+rid[cat[c].r[i]]];};
    auto getY=[&](int i)->const vector<int>&{return index2[x][z][rid[a.r[i]]*66+rid[cat[c].c[i]]];};
    int lx=1,ly=1,lz=1;
    for(int i=0;i<N;i++){
     lx+=admissible(i,x)&&!getX(i).empty();
     ly+=admissible(i,y)&&!getY(i).empty();
     lz+=admissible(i,z)&&!fetch(i).empty();
    }
    if(min({lx,ly,lz})<cutoff)continue;
    Cloud g=f;
    for(int pos:cat[c].xy)if(pos/N!=x&&pos%N!=y){
     int p=z*P+pos;
     for(int u=0;u<na;u++)if(A[u]/P!=z)add(g,A[u],p);
     for(int v=0;v<nb;v++)if(B[v]/P!=z)add(g,B[v],p);
    }
    // The line shared by X and Y must be included too.
    for(int pos:cat[c].xy)if(pos/N!=x&&pos%N!=y)
      for(R m=a.r[y];m;m&=m-1)if(countr_zero(m)!=z)add(g,countr_zero(m)*P+x*N+y,z*P+pos);
    lx=ly=lz=1;
    for(int h=0;h<N;h++)if(admissible(h,x))
      for(int q:getX(h))if(compatibleX(g,h,q)){lx++;break;}
    if(lx<cutoff)continue;
    for(int h=0;h<N;h++)if(admissible(h,y))
      for(int q:getY(h))if(compatibleY(g,h,q)){ly++;break;}
    if(ly<cutoff)continue;
    int limit=1;R test=0;
    for(int h=0;h<N;h++)if(h!=z){
     bool full=false;
     if(admissible(h,z))for(int q:fetch(h))if(!g[h].hits(packed[q])){full=true;break;}
     if(full)limit++;
     else test|=1<<h;
    }
    if(limit<cutoff)continue;
#if defined(NEAR) || defined(PACKED)
#ifndef PACKED
    Near chk;
#endif
    int score[N];
    for(int h=0;h<N;h++){
     score[h]=popcount(g[h].w[0])+popcount(g[h].w[1])+popcount(g[h].w[2]);
#ifdef PACKED
     int sz=almost[rid[a.c[h]]*66+rid[b.c[h]]].size();
     score[h]-=int(bit_width(unsigned(sz)))*4;
#endif
    }
    while(test&&limit>=cutoff){
     int h=countr_zero(test);
     for(R t=test&(test-1);t;t&=t-1)if(score[countr_zero(t)]>score[h])h=countr_zero(t);
     test^=1<<h;s.near++;
#ifdef PACKED
     auto &pool=almost[rid[a.c[h]]*66+rid[b.c[h]]];
     bool legal=false;
     for(auto &v:pool){
      if(!g[h].hits(v)){legal=true;break;}
     }
     if(!legal)limit--;
#else
     if(!chk.possible(x,y,a.c[h],b.c[h],g[h]))limit--;
#endif
    }
#endif
    limit=min({limit,lx,ly});
    if(limit>=cutoff){
      s.survive[min(limit,7)]++;
      #pragma omp critical(printsurv)
      cout<<x<<' '<<y<<' '<<z<<' '<<j<<' '<<k<<' '<<c<<' '<<limit<<'\n';
    }
   }
  }
 }
};
#ifndef RESIDUAL
int main(int argc,char**argv){
 if(argc>1)cutoff=atoi(argv[1]);
 assert(1<=cutoff&&cutoff<=5);
 auto start=chrono::steady_clock::now();prep();
#ifdef PACKED
 assert(argc==3);
 load(argv[2]);
#endif
 Stats total{};
 for(int i=0;i<6;i++)for(int j=i;j<6;j++)for(int k=0;k<4348;k++)
  index2[i][j][rid[cat[k].r[i]]*66+rid[cat[k].c[j]]].push_back(k);
 for(int x=0;x<6;x++)for(int y=x;y<6;y++){
#ifdef PACKED
  reindex(x,y);
#endif
  Task t;t.init(x,y);Stats s{};
  #pragma omp parallel for schedule(dynamic,4) reduction(+:s)
  for(int a=0;a<4348;a++)t.test(a,s);
  total.combine(s);
  cerr<<x<<' '<<y<<" pairs "<<s.pairs<<" consistent "<<s.consistent<<" valid "<<s.valid<<" near "<<s.near<<" survivors";
  for(int i=1;i<8;i++)cerr<<' '<<s.survive[i];
  cerr<<" t="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout.flush();assert(cout);
 long long left=accumulate(total.survive,total.survive+8,0LL);
 cerr<<"all pairs "<<total.pairs<<" consistent "<<total.consistent
     <<" valid "<<total.valid<<" near "<<total.near<<" residual "<<left<<endl;
 assert(total.pairs==7260632 && total.consistent==46349713 && total.valid==5639103);
#ifdef PACKED
 if(cutoff==1)assert(left==2995);
#endif
}
#endif
