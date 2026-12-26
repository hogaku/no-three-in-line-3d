#pragma once

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <exception>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace cube {
using namespace std;
using U = uint64_t;
using Clock = chrono::steady_clock;
constexpr int N = 12, P = 66;
using Grid = array<uint16_t,N>;  // y -> bitset of x
inline void check(bool ok, const string& why) {
    if (!ok) throw runtime_error(why);
}
template <class F> void workers(int threads, int jobs, F work) {
    atomic<int> next{0};
    vector<thread> pool;
    vector<exception_ptr> failures(threads);
    for (int id=0; id<threads; ++id) pool.emplace_back([&,id] {
        try {
            int j;
            while ((j=next.fetch_add(1)) < jobs) work(id,j);
        } catch (...) { failures[id]=current_exception(); }
    });
    for (auto& t:pool) t.join();
    for (auto& e:failures) if(e) rethrow_exception(e);
}
struct Bits {
    // Four rows per word. Bits outside the square stay zero.
    U w[3]{};
    void add(int x,int y) { w[y/4] |= U(1) << (16*(y%4)+x); }
    unsigned row(int y) const {return unsigned(w[y/4] >> (16*(y%4))) & 65535u;}
    void remove(const Bits& other) {
        for (int i=0;i<3;++i) w[i] &= ~other.w[i];
    }
};
struct FullPlanes {
    int n;
    vector<pair<int,int>> pairs;
    // ban[y][pair][old point] contains later cells collinear with
    // that old point and either new point on row y.
    using ForOld = array<Bits, N*N>;
    vector<vector<ForOld>> ban;
    explicit FullPlanes(int side) : n(side), ban(n) {
        for(int a=0;a<n;++a) for (int b=a+1;b<n;++b) pairs.emplace_back(a,b);
        for(int y=0;y<n;++y) {
            ban[y].resize(pairs.size());
            for(int p=0;p<int(pairs.size());++p) {
                auto [a,b]=pairs[p];
                for(int r=0;r<y;++r) for(int x=0;x<n;++x) {
                    auto& blocked=ban[y][p][r*n+x];
                    for(int j : {a,b}) for(int k=y+1;k<n;++k) {
                        int num=(j-x)*(k-y);
                        if(num%(y-r)!=0) continue;
                        int t=j+num/(y-r);
                        if(0<=t && t<n) blocked.add(t,k);
                    }
                }
            }
        }
    }
    struct Search {
        const FullPlanes& f;
        int n;
        Grid chosen{};
        int ids[2*N]{};
        vector<Grid>& result;
        void step(int y, Bits free, int p) {
            const auto [a,b]=f.pairs[p];
            chosen[y]=uint16_t((1u<<a)|(1u<<b));
            if (y==n-1) {result.push_back(chosen);return;}
            auto& table=f.ban[y][p];
            for(int i=0;i<2*y;++i) free.remove(table[ids[i]]);
            // Remaining columns need two points minus previous occupancies.
            unsigned seen=0, twice=0;
            for(int r=y+1;r<n;++r) {
                auto mask=free.row(r);
                if ((mask & (mask-1))==0) return;
                twice|=seen & mask; seen|=mask;
            }
            for(int r=0;r<=y;++r) {
                twice|=seen & chosen[r]; seen|=chosen[r];
            }
            if (twice != (1u<<n)-1) return;
            ids[2*y]=y*n+a; ids[2*y+1]=y*n+b;
            unsigned m=free.row(y+1);
            while(m) {
                int x=countr_zero(m);
                m&=m-1;
                // Number of pairs in lexicographic order before (x,x+1).
                int base=x*(2*n-1-x)/2;
                for(unsigned v=m;v;v&=v-1) step(y+1,free,base+countr_zero(v)-x-1);
            }
        }
    };
    vector<Grid> enumerate(int threads) const {
        vector<vector<Grid>> parts(threads);
        Bits free;
        for(int y=0;y<n;++y) for(int x=0;x<n;++x) free.add(x,y);
        workers(threads,int(pairs.size()),[&](int id,int j) {
            Search s{*this,n,{},{},parts[id]};
            s.step(0,free,j);
        });
        vector<Grid> all;
        for(auto& part:parts) all.insert(all.end(),part.begin(),part.end());
        sort(all.begin(),all.end());
        check(adjacent_find(all.begin(),all.end())==all.end(),"duplicate plane");
        return all;
    }
};
inline Grid transform(const Grid& g,int n,int code) {
    Grid z{};
    for(int y=0;y<n;++y) for(int x=0;x<n;++x) if (g[y]&(1<<x)) {
        int a=x,b=y;
        if(code&1) swap(a,b);
        if(code&2) a=n-1-a;
        if(code&4) b=n-1-b;
        z[b]|=uint16_t(1u<<a);
    }
    return z;
}
inline void validate(const Grid& g,int n) {
    vector<pair<int,int>> points;
    Grid transpose=transform(g,n,1);
    for(int y=0;y<n;++y) {
        check(popcount(g[y])==2 && popcount(transpose[y])==2,"bad row or column");
        for(int x=0;x<n;++x) if (g[y]&(1<<x)) {
            for(auto [a,b]:points) for(auto [c,d]:points)
                if((a!=c||b!=d) && (a-x)*(d-y)==(b-y)*(c-x)) throw runtime_error("collinear triple in plane");
            points.emplace_back(x,y);
        }
    }
}
inline vector<int> representatives(const vector<Grid>& all, int n) {
    vector<int> reps;
    for(int i=0;i<int(all.size());++i) {
        const auto& g=all[i];
        validate(g,n);
        bool first=true;
        for(int op=0;op<8;++op) {
            auto z=transform(g,n,op);
            check(binary_search(all.begin(),all.end(),z),"catalog not closed under square symmetries");
            if(z<g) first=false;
        }
        if(first) reps.push_back(i);
    }
    return reps;
}
} // namespace cube
