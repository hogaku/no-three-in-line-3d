// Check the two remaining directions for each tuple printed by cross.cpp.
#define RESIDUAL
#include "cross.cpp"
using Record=array<int,7>;
vector<int> entries[66*66];
bool testOther(const Record&row,int d){
 int a=1-d,b=2;
 int x=row[a],y=row[b],z=row[d];
 int xyz[3];
 bool seen[Q]{};
 vector<int> chosen;
 Cloud g{};
 for(int dir=0;dir<3;dir++)for(int v:cat[row[3+dir]].xy){
  xyz[dir]=row[dir];
  xyz[dir==0?1:0]=v/N;
  xyz[dir==2?1:2]=v%N;
  int p=xyz[d]*P+xyz[a]*N+xyz[b];
  if(!seen[p]){
   seen[p]=true;
   for(int q:chosen)add(g,p,q);
   chosen.push_back(p);
  }
 }
 int cap=24;
#ifdef TRACE_FINAL
 array<int,N> limits{};limits[z]=24;
#endif
 for(int h=0;h<N;h++)if(h!=z){
  int r=0,c=0;
  for(int i=0;i<N;i++){
   if(seen[h*P+x*N+i])r|=1<<i;
   if(seen[h*P+i*N+y])c|=1<<i;
  }
  assert(popcount(unsigned(r))==2&&popcount(unsigned(c))==2);
  int k=rid[r]*66+rid[c];
  bool full=false;
  if(min(h,N-1-h)<=z)for(auto q:entries[k])
   if(!g[h].hits(packed[q])){full=true;break;}
  int l=22;
  if(full)l=24;
  else for(const auto&v:almost[k])if(!g[h].hits(v)){l=23;break;}
  cap+=l;
#ifdef TRACE_FINAL
  limits[h]=l;
#endif
 }
#ifdef TRACE_FINAL
 if(d==1){
  for(int j=0;j<6;j++)cout<<row[j]<<',';
  for(int v:limits)cout<<v<<',';
  cout<<cap<<'\n';
 }
#endif
 return cap>=277;
}
int main(int argc,char**argv){
 assert(argc==3);prep();load(argv[1]);
 ifstream f(argv[2]);assert(f);
 vector<Record> todo;
 for(;;){
  Record a{};
  if(!(f>>a[0]))break;
  for(int i=1;i<7;i++){f>>a[i];assert(f);}
  assert(0<=a[0]&&a[0]<=a[1]&&a[1]<=a[2]&&a[2]<=5);
  for(int i=3;i<6;i++)assert(0<=a[i]&&a[i]<4348);
  todo.push_back(a);
 }
 assert(f.eof()&&todo.size()==2995);
 sort(todo.begin(),todo.end());
 assert(adjacent_find(todo.begin(),todo.end())==todo.end());
#ifdef TRACE_FINAL
 cout<<"x,y,z,A,B,C,y0,y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,upper\n";
#endif
 for(int d=0;d<2;d++){
  vector<Record> filtered;
  for(int x=0;x<=5;x++)for(int y=x;y<=5;y++){
   vector<Record> bucket;
   for(auto &r:todo)if(r[1-d]==x&&r[2]==y)bucket.push_back(r);
   if(bucket.empty())continue;
   reindex(x,y);
   for(auto&v:entries)v.clear();
   for(int i=0;i<(int)cat.size();i++)entries[rid[cat[i].r[x]]*66+rid[cat[i].c[y]]].push_back(i);
   for(auto &r:bucket)if(testOther(r,d))filtered.push_back(r);
  }
  cerr<<"axis "<<d<<" input "<<todo.size()<<" residual "<<filtered.size()<<endl;
  assert(filtered.size()==(d==0?22:0));
  todo.swap(filtered);
 }
 for(auto &r:todo){for(int i:r)cout<<i<<" ";cout<<'\n';}
 assert(todo.empty());
 cerr<<"PASS a(12) <= 276 (assuming 23/24-point plane catalog coverage)"<<endl;
}
