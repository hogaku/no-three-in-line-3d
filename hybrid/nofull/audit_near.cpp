// Read all.bin and independently check cardinality, legal lines, duplicate
// absence and closure under transposition. No enumeration code is reused.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Board=array<uint16_t,12>;
struct Mask {uint64_t v[3]{};};
Mask cannot[144][144];
static void require(bool v,const char* msg){if(!v)throw runtime_error(msg);}
int main(){
    for(int a=0;a<144;++a)for(int b=0;b<144;++b)if(a!=b){
        int dx=b%12-a%12,dy=b/12-a/12;
        int g=gcd(dx,dy);
        for(int t=-11;t<=11;++t)if(t&&t!=g){
            unsigned x=a%12+t*dx/g,y=a/12+t*dy/g;
            if(x<12&&y<12)cannot[a][b].v[y/4]|=1ull<<((y%4)*16+x);
        }
    }
    vector<Board> data,swapped;
    data.reserve(7978804);swapped.reserve(7978804);
    Board b{};
    while(fread(b.data(),sizeof(uint16_t),12,stdin)==12){
        Mask mask{};Board tr{};int p[24],n=0;
        for(int i=0;i<12;++i){
            require(b[i]<4096&&popcount(b[i])<=2,"invalid row");
            mask.v[i/4]|=uint64_t(b[i])<<(16*(i%4));
            for(unsigned k=b[i];k;k&=k-1){
                int j=countr_zero(k);p[n++]=12*i+j;tr[j]|=1u<<i;
            }
        }
        require(n==23,"wrong cardinality");
        uint64_t clash=0;
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            const auto& denied=cannot[p[i]][p[j]];
            for(int k=0;k<3;++k)clash|=denied.v[k]&mask.v[k];
        }
        require(!clash,"collinearity");
        data.push_back(b);swapped.push_back(tr);
    }
    require(data.size()==7978804,"number of entries");
    sort(data.begin(),data.end());sort(swapped.begin(),swapped.end());
    require(adjacent_find(data.begin(),data.end())==data.end(),"duplicates");
    require(data==swapped,"asymmetric catalog");
    printf("PASS %zu distinct legal 23-point boards; closed under transpose\n",data.size());
}
