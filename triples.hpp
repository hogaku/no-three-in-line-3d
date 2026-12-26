#pragma once
#include "planes.hpp"
#include <iomanip>
#include <sstream>

namespace cube {
// A plane is addressed by its two-point row and column signatures,
// and separately by the indices of its occupied cells.
struct Plane {
    uint8_t row[N]{}, col[N]{}, cells[2*N]{};
    Plane(const Grid& g,int n,const array<int,1<<N>& code) {
        auto t=transform(g,n,1);
        int pos=0;
        for(int y=0;y<n;++y) {
            row[y]=uint8_t(code[g[y]]);
            col[y]=uint8_t(code[t[y]]);
            for(int x=0;x<n;++x) if(g[y]&(1<<x)) cells[pos++]=uint8_t(y*n+x);
        }
        check(pos==2*n,"bad plane size");
    }
};
struct Catalog {
    int n,count,words;
    vector<Plane> planes;
    vector<int> reps;
    vector<U> incidence;
    Catalog(int n0,const vector<Grid>& grids, bool reduce)
      : n(n0),count(int(grids.size())),words((count+63)/64),
        reps(representatives(grids,n)),incidence(n*n*words) {
        array<int,1<<N> codes{};
        int size=0;
        for(unsigned i=0;i<(1u<<n);++i) if(popcount(i)==2) codes[i]=size++;
        check(size<=P,"signature capacity");
        for(int i=0;i<count;++i) {
            planes.emplace_back(grids[i],n,codes);
            for(int j=0;j<2*n;++j)
                incidence[planes.back().cells[j]*words+i/64] |= U(1)<<(i%64);
        }
        if(!reduce) {
            reps.resize(count); iota(reps.begin(),reps.end(),0);
        }
    }
};
struct Heights {
    int a,b,c;
    unsigned mask() const {return (1u<<a)|(1u<<b)|(1u<<c);}
    Heights reflected(int n) const {return {n-1-c,n-1-b,n-1-a};}
};
struct Projection {
    Heights h;
    vector<uint8_t> ok;
    static int idx(int a,int b,int c) {return (a*P+b)*P+c;}
    Projection(Heights heights,const Catalog& cat):h(heights),ok(P*P*P) {
        for(const Plane& q:cat.planes) ok[idx(q.row[h.a],q.row[h.b],q.row[h.c])]=1;
    }
    // Count cross-sections that could still be full. One full cross-section
    // must match all three signatures in one and the same catalog entry.
    int support(const Plane& a,const Plane& b,const Plane& c,int n) const {
        int r=0,s=0;
        for(int i=0;i<n;++i) r+=ok[idx(a.row[i],b.row[i],c.row[i])];
        if(!r) return 0;
        for(int i=0;i<n;++i) s+=ok[idx(a.col[i],b.col[i],c.col[i])];
        return min(r,s);
    }
};
struct Hist {
    U bins[N+1]{};
    int highest() const {for(int i=N;i>=0;--i) if (bins[i]) return i; return -1;}
    U total() const {return accumulate(begin(bins),end(bins),U(0));}
};
struct Result {
    U triples=0;
    vector<Hist> stats;
    explicit Result(size_t h):stats(h){}
};
// For gaps 1:d (or any common multiple), a point of the middle
// plane is forbidden exactly when (d*A+C)/(d+1) is integral and there.
// All computations use ordinary integer coordinates, not modular lines.
inline int middle(int n,int d,int a,int c) {
    int x=d*(a%n)+(c%n), y=d*(a/n)+(c/n);
    if (x%(d+1)||y%(d+1)) return -1;
    return (y/(d+1))*n+x/(d+1);
}
inline Result scan(const Catalog& cat,int d,const vector<Heights>& heights,int threads) {
    const int n=cat.n, W=cat.words;
    vector<Projection> checks;
    for(auto h:heights) {
        check(0<=h.a && h.a<h.b && h.b<h.c && h.c<n &&
              h.c-h.b==d*(h.b-h.a),"inconsistent height ratio");
        checks.emplace_back(h,cat);
    }
    const U tail=(cat.count%64==0) ? ~U(0) : (U(1)<<(cat.count%64))-1;
    vector<Result> local(threads,Result(heights.size()));
    workers(threads,int(cat.reps.size()),[&](int tid,int rep) {
        auto& result=local[tid];
        const Plane& A=cat.planes[cat.reps[rep]];
        vector<U> block(n*n*W),allowed(W);
        // block[p] is the bitset of B ruled out by A and outer point p in C.
        for(int p=0;p<n*n;++p) for(int j=0;j<2*n;++j) {
            int m=middle(n,d,A.cells[j],p);
            if(m<0) continue;
            const U* src=&cat.incidence[m*W];
            U* dst=&block[p*W];
            for(int w=0;w<W;++w) dst[w]|=src[w];
        }
        for(const Plane& C:cat.planes) {
            fill(allowed.begin(),allowed.end(),~U(0));
            allowed.back()=tail;
            for(int j=0;j<2*n;++j) {
                const U* mask=&block[C.cells[j]*W];
                for(int w=0;w<W;++w) allowed[w]&=~mask[w];
            }
            for(int w=0;w<W;++w) for(U bits=allowed[w];bits;bits&=bits-1) {
                const Plane& B=cat.planes[64*w+countr_zero(bits)];
                ++result.triples;
                for(size_t j=0;j<checks.size();++j)
                    ++result.stats[j].bins[checks[j].support(A,B,C,n)];
            }
        }
    });
    Result total(heights.size());
    for(const auto& r:local) {
        total.triples+=r.triples;
        for(size_t j=0;j<checks.size();++j)
            for(int k=0;k<=n;++k) total.stats[j].bins[k]+=r.stats[j].bins[k];
    }
    for(auto& hist:total.stats) check(hist.total()==total.triples,"incomplete tally");
    return total;
}
inline string show(unsigned m) {
    string s="{";
    for(int i=0;m;m>>=1,++i) if(m&1u) {
        if(s.size()>1) s+=",";
        s+=to_string(i);
    }
    return s+"}";
}
// One orientation is enough: reflect all heights for a d:1 triple.
inline vector<Heights> tests(int n,int d) {
    if(d==3) return n==12 ? vector<Heights>{{0,1,4},{7,8,11}} : vector<Heights>{};
    vector<Heights> v;
    for(int a=0;a<n;++a) for(int s=1;a+(d+1)*s<n;++s) {
        Heights h{a,a+s,a+(d+1)*s};
        if(d==1 && h.a>h.reflected(n).a) continue;
        v.push_back(h);
    }
    return v;
}
inline vector<unsigned> subsets(int n,int k) {
    vector<unsigned> sets;
    for(unsigned m=0;m<(1u<<n);++m) if(popcount(m)==k) sets.push_back(m);
    return sets;
}
inline void eliminate(vector<unsigned>& sets, unsigned triple) {
    erase_if(sets,[&](unsigned m){return (m&triple)==triple;});
}
// Direct pointwise reference for small catalogs; no symmetry, no bitsets.
inline U brute(const Catalog& cat, int d) {
    U count=0; int n=cat.n;
    for(auto& A:cat.planes) for(auto& B:cat.planes) for(auto& C:cat.planes) {
        bool good=true;
        for(int j=0;j<2*n && good;++j) for(int k=0;k<2*n && good;++k) {
            int a=A.cells[j], b=B.cells[k];
            int x=(d+1)*(b%n)-d*(a%n),y=(d+1)*(b/n)-d*(a/n);
            if(x<0 || x>=n || y<0 || y>=n) continue;
            for(int i=0;i<2*n;++i) if(C.cells[i]==n*y+x) good=false;
        }
        if(good) ++count;
    }
    return count;
}
} // namespace cube
