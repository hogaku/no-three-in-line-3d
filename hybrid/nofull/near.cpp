#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <thread>
#include <vector>
#include <immintrin.h>
// Upper bound experiments for 12x12x12. Enumerate 23-point planar layers:
// one singleton row, all others pairs. Horizontal and vertical reflection
// put the singleton row and column of its only point in 0..5 independently.
using namespace std;
struct alignas(32) Bits { uint16_t r[16]{}; };
Bits lines[144][144];
constexpr int W[21] = {0,2,0,4,0,0,5,4,3,0,7,5,5,4,0,9,6,7,3,3,0};
int index_xy(int x,int y) {
  int a=min(x,11-x), b=min(y,11-y);
  if (a>b) swap(a,b);
  return b*(b+1)/2+a;
}
struct Solver {
  int pts[23], best=999;
  uint64_t count=0;
  FILE *file=nullptr;
  FILE *binary=nullptr;
  void done() {
    ++count;
    if (binary) {
      uint16_t flat[4][12]{};
      for(int i:pts){
        int x=i%12,y=i/12;
        flat[0][y]|=1u<<x;flat[1][y]|=1u<<(11-x);
        flat[2][11-y]|=1u<<x;flat[3][11-y]|=1u<<(11-x);
      }
      if(fwrite(flat,sizeof(flat),1,binary)!=1)abort();
    }
    int val=0;
    for (int i:pts) val+=W[index_xy(i%12,i/12)];
    best=min(best,val);
    if (file && count%128==1) {
      for(int i:pts) fprintf(file,"%d ",i);
      fprintf(file,"\n");
    }
  }
  inline Bits update(Bits f,int p,int t){
    __m256i m=_mm256_load_si256((__m256i*)f.r);
    const Bits* line=lines[p];
    for(int i=0;i<t;++i)
      m=_mm256_andnot_si256(_mm256_load_si256((__m256i*)line[pts[i]].r),m);
    _mm256_store_si256((__m256i*)f.r,m);
    return f;
  }
  void dfs(Bits f,int rows,int seen,int twice,int t) {
    int r=0,len=13,one=seen,two=twice;
    for(unsigned s=rows;s;s&=s-1) {
      int y=countr_zero(s),a=f.r[y];
      int n=__builtin_popcount(a);
      if(n<2)return;
      if(n<len){r=y;len=n;}
      two|=one&a;one|=a;
    }
    if(one!=4095||__builtin_popcount(two)<11)return;
    for (unsigned m=f.r[r];m;m&=m-1) {
      int a=countr_zero(m),p=r*12+a;
      pts[t]=p;
      auto g=update(f,p,t);
      for(unsigned l=m&(m-1);l;l&=l-1){
        int b=countr_zero(l),q=r*12+b;
        pts[t+1]=q;
        if(t==21)done();
        else {
          int ab=(1<<a)|(1<<b);
          dfs(update(g,q,t+1),rows^(1<<r),seen|ab,twice|(seen&ab),t+2);
        }
      }
    }
  }
};
int main(int argc,char**argv){
  auto start=chrono::steady_clock::now();
  for(int i=0;i<144;++i)for(int j=0;j<144;++j)if(i!=j)
    for(int k=0;k<144;++k)if((j%12-i%12)*(k/12-i/12)==(k%12-i%12)*(j/12-i/12))
      lines[i][j].r[k/12]|=1<<(k%12);
  atomic<int> next(0);atomic<uint64_t> total(0);
  auto worker=[&](){
    int limit=argc>1?min(36,atoi(argv[1])):36;
    while(true){
      int j=next++;if(j>=limit)return;
      int y=j/6,x=j%6;
      Bits f;fill(f.r,f.r+12,4095);
      Solver s;char name[32];snprintf(name,sizeof(name),"sample%d.txt",j);
      s.file=fopen(name,"w");
      if(argc>2){
        snprintf(name,sizeof(name),"near%02d.bin",j);
        s.binary=fopen(name,"wb");
        if(!s.binary)abort();
      }
      s.pts[0]=y*12+x;
      s.dfs(f,4095^(1<<y),1<<x,0,1);
      if(s.file)fclose(s.file);
      if(s.binary&&fclose(s.binary))abort();
      total+=4*s.count;
      printf("y=%d x=%d planes=%llu minWeight=%d t=%.2f\n",y,x,(unsigned long long)s.count,s.best,chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
    }
  };
  thread t(worker);worker();t.join();
  printf("total after reflections: %llu\n",(unsigned long long)total);
}
