// Independent count for 23-point planes. Partition by the locations
// of BOTH deficient lines (row and column), fixing their points up front.
#include "../planes.hpp"
using namespace cube;
namespace {
Bits avoid[144][144];
struct Search {
    int p[23];
    long long visit(unsigned rows, Bits open, int k, int shortRow, unsigned one, unsigned two){
        if(!rows)return k==23;
        int r=-1,best=999;
        unsigned u=one,v=two;
        for(unsigned t=rows;t;t&=t-1){
            int i=countr_zero(t);
            unsigned a=open.row(i);
            int n=popcount(a);
            if(n<2-(i==shortRow))return 0;
            v|=u&a;u|=a;
            int cost=i==shortRow?n:n*(n-1)/2;
            if(cost<best)best=cost,r=i;
        }
        if(v!=4095)return 0;
        long long sum=0;
        unsigned next=rows^(1<<r);
        for(unsigned a=open.row(r);a;a&=a-1){
            int h=12*r+countr_zero(a);
            p[k]=h;
            auto f=open;
            for(int j=0;j<k;j++)f.remove(avoid[h][p[j]]);
            if(r==shortRow){
                unsigned m=a&-a;
                sum+=visit(next,f,k+1,shortRow,one|m,two|(one&m));
                continue;
            }
            for(unsigned b=(a&(a-1))&f.row(r);b;b&=b-1){
                int w=12*r+countr_zero(b);
                p[k+1]=w;
                auto g=f;
                for(int j=0;j<k;j++)g.remove(avoid[w][p[j]]);
                unsigned m=(a&-a)|(b&-b);
                sum+=visit(next,g,k+2,shortRow,one|m,two|(one&m));
            }
        }
        return sum;
    }
    long long run(int r,int c,int j,int i){
        unsigned line=1u<<c;
        Bits free;
        for(int a=0;a<12;a++)for(int b=0;b<12;b++)if(a!=r&&b!=c)free.add(b,a);
        p[0]=12*r+j;
        if(j==c)return visit(4095^(1<<r),free,1,-1,line,line);
        p[1]=12*i+c;
        free.remove(avoid[p[0]][p[1]]);
        // Treat the deficient column as already full for capacity tests.
        return visit(4095^(1<<r),free,2,i,line|(1u<<j),line);
    }
};
}
int main(int argc,char** argv){
    auto t=Clock::now();
    int threads=argc==2?stoi(argv[1]):8;
    check(threads>0,"bad thread count");
    for(int i=0;i<144;i++)for(int j=0;j<144;j++)if(i!=j){
        int x=i%12,y=i/12,a=j%12-x,b=j/12-y;
        int d=gcd(a,b);
        for(int k=-11;k<=11;k++)if(k&&k!=d){
            unsigned z=x+k*(a/d),w=y+k*(b/d);
            if(z<12&&w<12)avoid[i][j].add(z,w);
        }
    }
    vector<array<int,4>> jobs;
    for(int r=0;r<6;r++)for(int c=r;c<6;c++)
        for(int j=0;j<12;j++)for(int i=0;i<12;i++)
            if((r==i)==(c==j))jobs.push_back({r,c,j,i});
    vector<long long> counts(jobs.size());
    workers(threads,int(jobs.size()),[&](int,int k){
        auto [r,c,j,i]=jobs[k];
        counts[k]=Search{}.run(r,c,j,i);
    });
    long long total=0,m[6][6]{};
    for(int k=0;k<int(jobs.size());k++){
        auto [r,c,j,i]=jobs[k];
        m[r][c]+=counts[k];
        total+=(r==c?4:8)*counts[k];
    }
    for(int r=0;r<6;r++)for(int c=r;c<6;c++)
        cout<<"deficient row="<<r<<" col="<<c<<" count="<<m[r][c]<<endl;
    cout<<"total="<<total<<" seconds="<<chrono::duration<double>(Clock::now()-t).count()<<endl;
    check(total==7978804,"inconsistent totals");
}
