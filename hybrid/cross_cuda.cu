// CUDA port of hybrid/cross.cpp for ordinary, non-periodic n^3 grids (4 <= n <= 12).
// Exact algorithmic and statistical parity with the CPU verifier.
// Architecture: 3-stage compacting GPU pipeline
//   Stage 1: parallel over (x, y, A, B) pairs -> impose(A,B), filter C overlap, compact valid triples
//   Stage 2: parallel over valid triples      -> impose(A,B,C), ruledOut(budget=96), compact retries
//   Stage 3: parallel over retry triples      -> exact ruledOut(budget=-1) + central=true check
//
// Usage: cross_cuda SIDE EXTRA CATALOG (or - to generate) [WARM_ITERS]

#include "../triples.hpp"
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <memory>

using namespace cube;

#define CUDA_CHECK(call) do { \
    cudaError_t _e = (call); \
    if (_e != cudaSuccess) { \
        throw runtime_error(string("CUDA error at ") + __FILE__ + ":" + to_string(__LINE__) + ": " + cudaGetErrorString(_e)); \
    } \
} while (0)

namespace {

struct DevBits {
    uint64_t w[3];
    __host__ __device__ __forceinline__ void clear() { w[0] = 0; w[1] = 0; w[2] = 0; }
    __host__ __device__ __forceinline__ void add(int x, int y) {
        w[y >> 2] |= (1ULL << ((16 * (y & 3)) + x));
    }
    __host__ __device__ __forceinline__ unsigned row(int y) const {
        return (unsigned)((w[y >> 2] >> (16 * (y & 3))) & 65535u);
    }
    __host__ __device__ __forceinline__ void remove(const DevBits& o) {
        w[0] &= ~o.w[0]; w[1] &= ~o.w[1]; w[2] &= ~o.w[2];
    }
};

__host__ __device__ __forceinline__ bool dev_overlap(const DevBits& a, const DevBits& b) {
    return ((a.w[0] & b.w[0]) | (a.w[1] & b.w[1]) | (a.w[2] & b.w[2])) != 0;
}

struct DevBoard {
    DevBits b;
    uint16_t row[N];
    uint16_t col[N];
    uint8_t sig0[N];
    uint8_t sig1[N];
};

struct DevBlock3 {
    DevBits banned[3][N];
    __device__ __forceinline__ void clear(int n) {
        for (int d = 0; d < 3; ++d)
            for (int i = 0; i < n; ++i)
                banned[d][i].clear();
    }
    __device__ __forceinline__ void mark(unsigned v) {
        int x = v >> 8, y = (v >> 4) & 15, z = v & 15;
        banned[0][x].add(z, y);
        banned[1][y].add(z, x);
        banned[2][z].add(y, x);
    }
};

struct Triple {
    uint8_t task_idx, x, y, z;
    uint16_t ia, ib, ic, pad;
};

struct DevTaskStats {
    unsigned long long consistent;
    unsigned long long center;
    unsigned long long valid;
    unsigned long long nearCalls;
    unsigned long long nearPass;
    unsigned long long deferred;
    unsigned long long retries;
    unsigned long long restored;
    unsigned long long restoredValid;
    unsigned long long stage[4];
    unsigned long long left;
};

struct DevCtx {
    int n, m, stop, v, num_tasks;
    unsigned mask;
    const DevBoard* boards;
    const uint16_t* lines;      // v * v * N
    const DevBits* ban;         // (N*N) * (N*N)
    const uint16_t* xy;         // 3 * n * m * (2*N)
    const uint8_t* code;        // 1 << N
    const int32_t* cross_off;   // n*n*P*P + 1
    const int32_t* cross_dat;
    const int32_t* slice_off;   // n*P + 1
    const int32_t* slice_dat;
    const uint8_t* task_x;
    const uint8_t* task_y;
    const uint64_t* pair_off;   // num_tasks * m + 1
};

__device__ __forceinline__ const uint16_t* dev_points(const DevCtx& ctx, int axis, int h, int b) {
    return ctx.xy + (((size_t)axis * ctx.n + h) * ctx.m + b) * (2 * N);
}

__device__ __forceinline__ int dev_key(const DevCtx& ctx, int i, int j, int a, int b) {
    return ((i * ctx.n + j) * P + a) * P + b;
}

__device__ __forceinline__ void dev_impose(
    const DevCtx& ctx, DevBlock3& dst, const uint16_t* a, const uint16_t* b
) {
    const int two_n = 2 * ctx.n;
    const size_t stride_a = (size_t)ctx.v * N;
    for (int i = 0; i < two_n; ++i) {
        const uint16_t* row = ctx.lines + (size_t)a[i] * stride_a;
        for (int j = 0; j < two_n; ++j) {
            const uint16_t* l = row + (size_t)b[j] * N;
            for (int k = 0; l[k]; ++k) dst.mark(l[k] - 1);
        }
    }
}

struct NearFrame {
    DevBits free;
    uint16_t rows;
    uint16_t opts;
    uint16_t orig;
    uint16_t a_cur;
    uint16_t b_cur;
    uint8_t r;
    uint8_t used;
    uint8_t slack;
    uint8_t need;
    uint8_t phase;
};

// Iterative exact mirror of Engine::Near::run / solve in hybrid/cross.cpp.
__device__ bool dev_near_run(
    const DevCtx& ctx, const DevBits& deny, int r0, int c0, int row0, int col0, int& budget
) {
    const int n = ctx.n;
    uint8_t taken[2 * N];
    unsigned filled[N];
    int k = 0;
    DevBits free0;
    free0.clear();
    for (int y = 0; y < n; ++y) {
        filled[y] = (y == r0) ? (unsigned)row0 : ((((unsigned)col0 >> y) & 1u) << c0);
        if (deny.row(y) & filled[y]) return false;
        for (unsigned t = filled[y]; t; t &= t - 1)
            taken[k++] = (uint8_t)(y * n + (__ffs(t) - 1));
        unsigned can = ctx.mask & ~deny.row(y) & ~(1u << c0);
        if (y != r0) free0.w[y >> 2] |= ((uint64_t)can) << (16 * (y & 3));
    }
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < i; ++j)
            free0.remove(ctx.ban[(int)taken[i] * (N * N) + (int)taken[j]]);

    NearFrame stack[N];
    int sp = -1;

    constexpr int PUSH_OK = 0;
    constexpr int PUSH_PRUNED = 1;
    constexpr int PUSH_FOUND = 2;

    auto push_node = [&](unsigned rows, const DevBits& free_bits, int used, int slack) -> int {
        if (budget == 0) return PUSH_FOUND;
        if (budget > 0) --budget;
        if (!rows) return (used >= 2 * n - 1) ? PUSH_FOUND : PUSH_PRUNED;

        unsigned once = 0, twice = 0;
        int best = 1000, best_r = -1, def = 0;
        for (int i = 0; i < n; ++i) {
            unsigned f = filled[i];
            if (rows & (1u << i)) {
                unsigned avail = free_bits.row(i);
                int cnt = __popc(avail);
                int want = 2 - __popc(f);
                if (want > cnt) def += (want - cnt);
                if (def > slack) return PUSH_PRUNED;
                int cost = (want == 2) ? (cnt * (cnt - 1) / 2) : cnt;
                if (cost < best) { best_r = i; best = cost; }
                f |= avail;
            }
            twice |= (once & f);
            once |= f;
        }
        if (__popc(once) + __popc(twice) < 2 * n - 1) return PUSH_PRUNED;

        NearFrame& fr = stack[++sp];
        fr.free = free_bits;
        fr.rows = (uint16_t)rows;
        fr.r = (uint8_t)best_r;
        fr.opts = (uint16_t)free_bits.row(best_r);
        fr.orig = (uint16_t)filled[best_r];
        fr.used = (uint8_t)used;
        fr.slack = (uint8_t)slack;
        fr.need = (uint8_t)(2 - __popc(fr.orig));
        if (fr.need == 2) {
            fr.phase = 0;
            fr.a_cur = fr.opts;
            fr.b_cur = (uint16_t)(fr.a_cur & (fr.a_cur - 1));
        } else if (fr.need == 1 || fr.slack > 0) {
            fr.phase = 1;
            fr.a_cur = fr.opts;
            fr.b_cur = 0;
        } else {
            fr.phase = 3;
            fr.a_cur = 0;
            fr.b_cur = 0;
        }
        return PUSH_OK;
    };

    int init_res = push_node(ctx.mask ^ (1u << r0), free0, k, 1);
    if (init_res == PUSH_FOUND) return true;
    if (init_res == PUSH_PRUNED) return false;

    while (sp >= 0) {
        NearFrame& f = stack[sp];
        unsigned bits = 0;
        int shortfall = 0;
        bool has_child = false;

        if (f.phase == 0) {
            while (f.a_cur && !f.b_cur) {
                f.a_cur &= (uint16_t)(f.a_cur - 1);
                f.b_cur = (uint16_t)(f.a_cur & (f.a_cur - 1));
            }
            if (f.a_cur && f.b_cur) {
                unsigned la = f.a_cur & (~(unsigned)f.a_cur + 1u);
                unsigned lb = f.b_cur & (~(unsigned)f.b_cur + 1u);
                bits = la | lb;
                shortfall = 0;
                f.b_cur &= (uint16_t)(f.b_cur - 1);
                has_child = true;
            } else {
                if (f.need == 1 || f.slack > 0) {
                    f.phase = 1;
                    f.a_cur = f.opts;
                } else {
                    f.phase = 3;
                }
                continue;
            }
        } else if (f.phase == 1) {
            if (f.a_cur) {
                bits = f.a_cur & (~(unsigned)f.a_cur + 1u);
                shortfall = (int)f.need - 1;
                f.a_cur &= (uint16_t)(f.a_cur - 1);
                has_child = true;
            } else {
                f.phase = (f.need == 1 && f.slack > 0) ? 2 : 3;
                continue;
            }
        } else if (f.phase == 2) {
            f.phase = 3;
            bits = 0;
            shortfall = 1;
            has_child = true;
        } else {
            filled[f.r] = f.orig;
            --sp;
            continue;
        }

        if (has_child) {
            DevBits next = f.free;
            int idx = f.used;
            for (unsigned t = bits; t; t &= t - 1) {
                int p = (int)f.r * n + (__ffs(t) - 1);
                taken[idx++] = (uint8_t)p;
                for (int j = 0; j < f.used; ++j)
                    next.remove(ctx.ban[p * (N * N) + (int)taken[j]]);
            }
            filled[f.r] = f.orig | bits;
            int res = push_node(f.rows ^ (1u << f.r), next, idx, (int)f.slack - shortfall);
            if (res == PUSH_FOUND) return true;
            if (res == PUSH_PRUNED) filled[f.r] = f.orig;
        }
    }
    return false;
}

struct DevLayer { int h, score; };

__device__ bool dev_impossible(
    const DevCtx& ctx,
    const DevBits* deny, int h, int r, int c,
    const uint16_t* row, const uint16_t* col,
    unsigned long long& nearCalls, unsigned long long& nearPass, unsigned long long& deferred,
    int budget, bool central
) {
    const int n = ctx.n;
    int f = 1, k = 0;
    DevLayer candidates[N];
    for (int j = 0; j < n; ++j) if (j != h) {
        int cid = dev_key(ctx, r, c, ctx.code[row[j]], ctx.code[col[j]]);
        int beg = ctx.cross_off[cid], end = ctx.cross_off[cid + 1];
        bool full = false;
        int dist_j = (j < n - 1 - j) ? j : (n - 1 - j);
        if (!central || dist_j <= h) {
            for (int p = beg; p < end; ++p) {
                int b = ctx.cross_dat[p];
                if (!dev_overlap(deny[j], ctx.boards[b].b)) { full = true; break; }
            }
        }
        if (full) {
            ++f;
        } else {
            int sc = __popcll(deny[j].w[0]) + __popcll(deny[j].w[1]) + __popcll(deny[j].w[2]);
            candidates[k++] = {j, sc};
        }
    }
    if (f < ctx.stop) return true;
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            if (candidates[j].score > candidates[i].score) {
                DevLayer tmp = candidates[i];
                candidates[i] = candidates[j];
                candidates[j] = tmp;
            }
        }
        int j = candidates[i].h;
        ++nearCalls;
        int b = budget;
        if (dev_near_run(ctx, deny[j], r, c, row[j], col[j], b)) {
            if (b == 0) ++deferred;
            else ++nearPass;
        } else if (--f < ctx.stop) {
            return true;
        }
    }
    return false;
}

__global__ void stage1_filter_kernel(
    DevCtx ctx, uint64_t total_pairs,
    Triple* valid_out, unsigned int* valid_count, unsigned int max_valid, unsigned int* overflow_flag,
    DevTaskStats* stats
) {
    uint64_t tid = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= total_pairs) return;

    // Binary search pair_off[0..num_tasks*m] to locate (task_idx, ia) and local ib index.
    int lo = 0, hi = ctx.num_tasks * ctx.m;
    while (lo + 1 < hi) {
        int mid = (lo + hi) >> 1;
        if (ctx.pair_off[mid] <= tid) lo = mid;
        else hi = mid;
    }
    int task_idx = lo / ctx.m;
    int ia = lo % ctx.m;
    int x = ctx.task_x[task_idx];
    int y = ctx.task_y[task_idx];
    const DevBoard& A = ctx.boards[ia];
    int slice_key = x * P + A.sig0[y];
    int ib_local = (int)(tid - ctx.pair_off[lo]);
    int ib = ctx.slice_dat[ctx.slice_off[slice_key] + ib_local];
    const DevBoard& B = ctx.boards[ib];

    const uint16_t* ap = dev_points(ctx, 0, x, ia);
    const uint16_t* bp = dev_points(ctx, 1, y, ib);
    DevBlock3 base;
    base.clear(ctx.n);
    dev_impose(ctx, base, ap, bp);

    const int half = (ctx.n - 1) / 2;
    unsigned long long l_consistent = 0, l_center = 0, l_valid = 0;
    unsigned long long l_restored = 0, l_restoredValid = 0;

    for (int z = y; z <= half; ++z) {
        unsigned long long weight = (unsigned long long)(1 + (x * 2 != ctx.n - 1))
            * (1 + (y * 2 != ctx.n - 1))
            * (1 + (z * 2 != ctx.n - 1))
            * (x == z ? 1 : (x == y || y == z ? 3 : 6));
        int ckey = dev_key(ctx, x, y, A.sig1[z], B.sig1[z]);
        int beg = ctx.cross_off[ckey], end = ctx.cross_off[ckey + 1];
        unsigned center_bit = (A.row[y] >> z) & 1u;
        for (int p = beg; p < end; ++p) {
            int ic = ctx.cross_dat[p];
            ++l_consistent;
            l_center += center_bit;
            l_restored += weight;
            if (dev_overlap(base.banned[2][z], ctx.boards[ic].b)) continue;
            ++l_valid;
            l_restoredValid += weight;
            unsigned int slot = atomicAdd(valid_count, 1u);
            if (slot < max_valid) {
                Triple tr;
                tr.task_idx = (uint8_t)task_idx;
                tr.x = (uint8_t)x; tr.y = (uint8_t)y; tr.z = (uint8_t)z;
                tr.ia = (uint16_t)ia; tr.ib = (uint16_t)ib; tr.ic = (uint16_t)ic; tr.pad = 0;
                valid_out[slot] = tr;
            } else {
                atomicExch(overflow_flag, 1u);
            }
        }
    }

    if (l_consistent) {
        atomicAdd(&stats[task_idx].consistent, l_consistent);
        atomicAdd(&stats[task_idx].center, l_center);
        atomicAdd(&stats[task_idx].restored, l_restored);
    }
    if (l_valid) {
        atomicAdd(&stats[task_idx].valid, l_valid);
        atomicAdd(&stats[task_idx].restoredValid, l_restoredValid);
    }
}

__global__ void stage2_budget96_kernel(
    DevCtx ctx, const Triple* valid_in, unsigned int num_valid,
    Triple* retry_out, unsigned int* retry_count, unsigned int max_retry, unsigned int* overflow_flag,
    DevTaskStats* stats
) {
    unsigned int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= num_valid) return;

    Triple tr = valid_in[tid];
    const DevBoard& A = ctx.boards[tr.ia];
    const DevBoard& B = ctx.boards[tr.ib];
    const DevBoard& C = ctx.boards[tr.ic];

    const uint16_t* ap = dev_points(ctx, 0, tr.x, tr.ia);
    const uint16_t* bp = dev_points(ctx, 1, tr.y, tr.ib);
    const uint16_t* cp = dev_points(ctx, 2, tr.z, tr.ic);

    DevBlock3 all;
    all.clear(ctx.n);
    dev_impose(ctx, all, ap, bp);
    dev_impose(ctx, all, cp, ap);
    dev_impose(ctx, all, cp, bp);

    unsigned long long nc = 0, np = 0, df = 0;
    int pruned_stage = -1;
    if (dev_impossible(ctx, all.banned[2], tr.z, tr.x, tr.y, A.col, B.col, nc, np, df, 96, false)) {
        pruned_stage = 2;
    } else if (dev_impossible(ctx, all.banned[1], tr.y, tr.x, tr.z, A.row, C.col, nc, np, df, 96, false)) {
        pruned_stage = 1;
    } else if (dev_impossible(ctx, all.banned[0], tr.x, tr.y, tr.z, B.row, C.row, nc, np, df, 96, false)) {
        pruned_stage = 0;
    }

    int ti = tr.task_idx;
    if (nc) atomicAdd(&stats[ti].nearCalls, nc);
    if (np) atomicAdd(&stats[ti].nearPass, np);
    if (df) atomicAdd(&stats[ti].deferred, df);

    if (pruned_stage >= 0) {
        atomicAdd(&stats[ti].stage[pruned_stage], 1ULL);
    } else {
        atomicAdd(&stats[ti].retries, 1ULL);
        unsigned int slot = atomicAdd(retry_count, 1u);
        if (slot < max_retry) retry_out[slot] = tr;
        else atomicExch(overflow_flag, 2u);
    }
}

__global__ void stage3_exact_kernel(
    DevCtx ctx, const Triple* retry_in, unsigned int num_retry,
    DevTaskStats* stats, int* first_example, unsigned int* has_example
) {
    unsigned int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= num_retry) return;

    Triple tr = retry_in[tid];
    const DevBoard& A = ctx.boards[tr.ia];
    const DevBoard& B = ctx.boards[tr.ib];
    const DevBoard& C = ctx.boards[tr.ic];

    const uint16_t* ap = dev_points(ctx, 0, tr.x, tr.ia);
    const uint16_t* bp = dev_points(ctx, 1, tr.y, tr.ib);
    const uint16_t* cp = dev_points(ctx, 2, tr.z, tr.ic);

    DevBlock3 all;
    all.clear(ctx.n);
    dev_impose(ctx, all, ap, bp);
    dev_impose(ctx, all, cp, ap);
    dev_impose(ctx, all, cp, bp);

    unsigned long long nc = 0, np = 0, df = 0;
    int pruned_stage = -1;
    if (dev_impossible(ctx, all.banned[2], tr.z, tr.x, tr.y, A.col, B.col, nc, np, df, -1, false)) {
        pruned_stage = 2;
    } else if (dev_impossible(ctx, all.banned[1], tr.y, tr.x, tr.z, A.row, C.col, nc, np, df, -1, false)) {
        pruned_stage = 1;
    } else if (dev_impossible(ctx, all.banned[0], tr.x, tr.y, tr.z, B.row, C.row, nc, np, df, -1, false)) {
        pruned_stage = 0;
    } else if (
        dev_impossible(ctx, all.banned[2], tr.z, tr.x, tr.y, A.col, B.col, nc, np, df, -1, true) ||
        dev_impossible(ctx, all.banned[1], tr.y, tr.x, tr.z, A.row, C.col, nc, np, df, -1, true) ||
        dev_impossible(ctx, all.banned[0], tr.x, tr.y, tr.z, B.row, C.row, nc, np, df, -1, true)
    ) {
        pruned_stage = 3;
    }

    int ti = tr.task_idx;
    if (nc) atomicAdd(&stats[ti].nearCalls, nc);
    if (np) atomicAdd(&stats[ti].nearPass, np);
    if (df) atomicAdd(&stats[ti].deferred, df);

    if (pruned_stage >= 0) {
        atomicAdd(&stats[ti].stage[pruned_stage], 1ULL);
    } else {
        atomicAdd(&stats[ti].left, 1ULL);
        if (atomicCAS(has_example, 0u, 1u) == 0u) {
            first_example[0] = tr.x; first_example[1] = tr.y; first_example[2] = tr.z;
            first_example[3] = tr.ia; first_example[4] = tr.ib; first_example[5] = tr.ic;
        }
    }
}

struct HostData {
    int n, m, stop, v, num_tasks;
    unsigned mask;
    vector<DevBoard> boards;
    vector<uint16_t> lines;
    vector<DevBits> ban;
    vector<uint16_t> xy;
    vector<uint8_t> code;
    vector<int32_t> cross_off, cross_dat;
    vector<int32_t> slice_off, slice_dat;
    vector<uint8_t> task_x, task_y;
    vector<uint64_t> pair_off;
    uint64_t total_pairs = 0;

    HostData(int side, const vector<Grid>& full, int extra)
        : n(side), m(int(full.size())), stop(extra), v(side * side * side),
          mask((1u << side) - 1u), boards(m), lines((size_t)v * v * N, 0),
          ban((N * N) * (N * N)), xy((size_t)3 * n * m * (2 * N), 0), code(1 << N, 0) {
        for (auto& b : ban) b.clear();
        int rank = 0;
        for (unsigned p = 0; p <= mask; ++p)
            if (popcount(p) == 2) code[p] = (uint8_t)rank++;

        vector<vector<int32_t>> slice_vec(n * P);
        vector<vector<int32_t>> cross_vec((size_t)n * n * P * P);
        auto id3 = [&](int x, int y, int z) { return (x * n + y) * n + z; };
        auto ckey = [&](int i, int j, int a, int b) { return ((i * n + j) * P + a) * P + b; };

        for (int i = 0; i < m; ++i) {
            auto& a = boards[i];
            a.b.clear();
            auto t = transform(full[i], n, 1);
            int q = 0;
            for (int r = 0; r < n; ++r) {
                a.row[r] = full[i][r];
                a.col[r] = t[r];
                a.sig0[r] = code[a.row[r]];
                a.sig1[r] = code[a.col[r]];
                slice_vec[r * P + a.sig0[r]].push_back(i);
                for (int c = 0; c < n; ++c) if ((a.row[r] >> c) & 1u) {
                    a.b.add(c, r);
                    for (int h = 0; h < n; ++h) {
                        xy[(((size_t)0 * n + h) * m + i) * (2 * N) + q] = (uint16_t)id3(h, r, c);
                        xy[(((size_t)1 * n + h) * m + i) * (2 * N) + q] = (uint16_t)id3(r, h, c);
                        xy[(((size_t)2 * n + h) * m + i) * (2 * N) + q] = (uint16_t)id3(r, c, h);
                    }
                    ++q;
                }
            }
            check(q == 2 * n, "bad board cardinality");
            for (int r = 0; r < n; ++r)
                for (int c = 0; c < n; ++c)
                    cross_vec[ckey(r, c, a.sig0[r], a.sig1[c])].push_back(i);
        }

        slice_off.resize(n * P + 1, 0);
        for (int i = 0; i < n * P; ++i) {
            slice_off[i + 1] = slice_off[i] + (int32_t)slice_vec[i].size();
            slice_dat.insert(slice_dat.end(), slice_vec[i].begin(), slice_vec[i].end());
        }
        cross_off.resize((size_t)n * n * P * P + 1, 0);
        for (size_t i = 0; i < cross_vec.size(); ++i) {
            cross_off[i + 1] = cross_off[i] + (int32_t)cross_vec[i].size();
            cross_dat.insert(cross_dat.end(), cross_vec[i].begin(), cross_vec[i].end());
        }

        for (int a = 0; a < n * n; ++a)
            for (int b = 0; b < a; ++b)
                for (int c = 0; c < n * n; ++c) {
                    if (c == a || c == b) continue;
                    if ((a / n - c / n) * (b % n - c % n) == (b / n - c / n) * (a % n - c % n)) {
                        ban[a * (N * N) + b].add(c % n, c / n);
                        ban[b * (N * N) + a].add(c % n, c / n);
                    }
                }

        for (int a = 0; a < v; ++a) {
            int x = a / (n * n), y = (a / n) % n, z = a % n;
            for (int b = 0; b < a; ++b) {
                int dx = b / (n * n) - x, dy = (b / n) % n - y, dz = b % n - z;
                int g = gcd(gcd(dx, dy), dz);
                uint16_t* out1 = &lines[((size_t)a * v + b) * N];
                uint16_t* out2 = &lines[((size_t)b * v + a) * N];
                int cnt = 0;
                for (int k = 1 - n; k < n; ++k) if (k && k != g) {
                    int i = x + k * (dx / g), j = y + k * (dy / g), l = z + k * (dz / g);
                    if (min({i, j, l}) >= 0 && max({i, j, l}) < n) {
                        uint16_t val = (uint16_t)(1 + 256 * i + 16 * j + l);
                        out1[cnt] = val;
                        out2[cnt] = val;
                        ++cnt;
                    }
                }
            }
        }

        int h = (n - 1) / 2;
        for (int x = 0; x <= h; ++x)
            for (int y = x; y <= h; ++y) {
                task_x.push_back((uint8_t)x);
                task_y.push_back((uint8_t)y);
            }
        num_tasks = (int)task_x.size();

        pair_off.resize((size_t)num_tasks * m + 1, 0);
        for (int t = 0; t < num_tasks; ++t) {
            int x = task_x[t], y = task_y[t];
            for (int ia = 0; ia < m; ++ia) {
                int sk = x * P + boards[ia].sig0[y];
                int cnt = slice_off[sk + 1] - slice_off[sk];
                pair_off[(size_t)t * m + ia + 1] = pair_off[(size_t)t * m + ia] + (uint64_t)cnt;
            }
        }
        total_pairs = pair_off.back();
    }
};

struct GpuBuffers {
    DevCtx ctx{};
    DevBoard* d_boards = nullptr;
    uint16_t* d_lines = nullptr;
    DevBits* d_ban = nullptr;
    uint16_t* d_xy = nullptr;
    uint8_t* d_code = nullptr;
    int32_t* d_cross_off = nullptr;
    int32_t* d_cross_dat = nullptr;
    int32_t* d_slice_off = nullptr;
    int32_t* d_slice_dat = nullptr;
    uint8_t* d_task_x = nullptr;
    uint8_t* d_task_y = nullptr;
    uint64_t* d_pair_off = nullptr;

    Triple* d_valid = nullptr;
    Triple* d_retry = nullptr;
    unsigned int* d_valid_cnt = nullptr;
    unsigned int* d_retry_cnt = nullptr;
    unsigned int* d_overflow = nullptr;
    DevTaskStats* d_stats = nullptr;
    int* d_example = nullptr;
    unsigned int* d_has_example = nullptr;
    unsigned int max_valid = 0;
    unsigned int max_retry = 0;

    void alloc_and_upload(const HostData& hd) {
        auto up = [](auto** dst, const auto& vec) {
            size_t bytes = vec.size() * sizeof(vec[0]);
            if (bytes == 0) bytes = sizeof(vec[0]);
            CUDA_CHECK(cudaMalloc(dst, bytes));
            if (!vec.empty())
                CUDA_CHECK(cudaMemcpy(*dst, vec.data(), vec.size() * sizeof(vec[0]), cudaMemcpyHostToDevice));
        };
        up(&d_boards, hd.boards);
        up(&d_lines, hd.lines);
        up(&d_ban, hd.ban);
        up(&d_xy, hd.xy);
        up(&d_code, hd.code);
        up(&d_cross_off, hd.cross_off);
        up(&d_cross_dat, hd.cross_dat);
        up(&d_slice_off, hd.slice_off);
        up(&d_slice_dat, hd.slice_dat);
        up(&d_task_x, hd.task_x);
        up(&d_task_y, hd.task_y);
        up(&d_pair_off, hd.pair_off);

        max_valid = (hd.n >= 12) ? 8000000u : 1500000u;
        max_retry = max_valid;
        CUDA_CHECK(cudaMalloc(&d_valid, (size_t)max_valid * sizeof(Triple)));
        CUDA_CHECK(cudaMalloc(&d_retry, (size_t)max_retry * sizeof(Triple)));
        CUDA_CHECK(cudaMalloc(&d_valid_cnt, sizeof(unsigned int)));
        CUDA_CHECK(cudaMalloc(&d_retry_cnt, sizeof(unsigned int)));
        CUDA_CHECK(cudaMalloc(&d_overflow, sizeof(unsigned int)));
        CUDA_CHECK(cudaMalloc(&d_stats, (size_t)hd.num_tasks * sizeof(DevTaskStats)));
        CUDA_CHECK(cudaMalloc(&d_example, 6 * sizeof(int)));
        CUDA_CHECK(cudaMalloc(&d_has_example, sizeof(unsigned int)));

        ctx.n = hd.n; ctx.m = hd.m; ctx.stop = hd.stop; ctx.v = hd.v;
        ctx.num_tasks = hd.num_tasks; ctx.mask = hd.mask;
        ctx.boards = d_boards; ctx.lines = d_lines; ctx.ban = d_ban;
        ctx.xy = d_xy; ctx.code = d_code;
        ctx.cross_off = d_cross_off; ctx.cross_dat = d_cross_dat;
        ctx.slice_off = d_slice_off; ctx.slice_dat = d_slice_dat;
        ctx.task_x = d_task_x; ctx.task_y = d_task_y; ctx.pair_off = d_pair_off;
    }

    ~GpuBuffers() {
        cudaFree(d_boards); cudaFree(d_lines); cudaFree(d_ban); cudaFree(d_xy);
        cudaFree(d_code); cudaFree(d_cross_off); cudaFree(d_cross_dat);
        cudaFree(d_slice_off); cudaFree(d_slice_dat); cudaFree(d_task_x);
        cudaFree(d_task_y); cudaFree(d_pair_off);
        cudaFree(d_valid); cudaFree(d_retry); cudaFree(d_valid_cnt);
        cudaFree(d_retry_cnt); cudaFree(d_overflow); cudaFree(d_stats);
        cudaFree(d_example); cudaFree(d_has_example);
    }
};

struct RunTimings {
    double stage1_ms = 0, stage2_ms = 0, stage3_ms = 0, d2h_ms = 0, total_ms = 0;
    unsigned int num_valid = 0, num_retry = 0;
};

RunTimings run_gpu_once(
    const HostData& hd, GpuBuffers& gb,
    vector<DevTaskStats>& h_stats, int h_example[6], unsigned int& h_has_example
) {
    RunTimings rt{};
    cudaEvent_t e0, e1, e2, e3, e4;
    CUDA_CHECK(cudaEventCreate(&e0));
    CUDA_CHECK(cudaEventCreate(&e1));
    CUDA_CHECK(cudaEventCreate(&e2));
    CUDA_CHECK(cudaEventCreate(&e3));
    CUDA_CHECK(cudaEventCreate(&e4));

    CUDA_CHECK(cudaMemset(gb.d_valid_cnt, 0, sizeof(unsigned int)));
    CUDA_CHECK(cudaMemset(gb.d_retry_cnt, 0, sizeof(unsigned int)));
    CUDA_CHECK(cudaMemset(gb.d_overflow, 0, sizeof(unsigned int)));
    CUDA_CHECK(cudaMemset(gb.d_stats, 0, (size_t)hd.num_tasks * sizeof(DevTaskStats)));
    CUDA_CHECK(cudaMemset(gb.d_example, 0, 6 * sizeof(int)));
    CUDA_CHECK(cudaMemset(gb.d_has_example, 0, sizeof(unsigned int)));

    CUDA_CHECK(cudaEventRecord(e0));
    if (hd.total_pairs > 0) {
        const int block = 256;
        uint64_t grid = (hd.total_pairs + block - 1) / block;
        stage1_filter_kernel<<<(unsigned int)grid, block>>>(
            gb.ctx, hd.total_pairs, gb.d_valid, gb.d_valid_cnt, gb.max_valid, gb.d_overflow, gb.d_stats
        );
        CUDA_CHECK(cudaGetLastError());
    }
    CUDA_CHECK(cudaEventRecord(e1));
    CUDA_CHECK(cudaEventSynchronize(e1));

    unsigned int overflow = 0;
    CUDA_CHECK(cudaMemcpy(&rt.num_valid, gb.d_valid_cnt, sizeof(unsigned int), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&overflow, gb.d_overflow, sizeof(unsigned int), cudaMemcpyDeviceToHost));
    check(overflow == 0, "GPU valid buffer overflow (increase max_valid)");

    if (rt.num_valid > 0) {
        const int block = 128;
        unsigned int grid = (rt.num_valid + block - 1) / block;
        stage2_budget96_kernel<<<grid, block>>>(
            gb.ctx, gb.d_valid, rt.num_valid, gb.d_retry, gb.d_retry_cnt, gb.max_retry, gb.d_overflow, gb.d_stats
        );
        CUDA_CHECK(cudaGetLastError());
    }
    CUDA_CHECK(cudaEventRecord(e2));
    CUDA_CHECK(cudaEventSynchronize(e2));

    CUDA_CHECK(cudaMemcpy(&rt.num_retry, gb.d_retry_cnt, sizeof(unsigned int), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&overflow, gb.d_overflow, sizeof(unsigned int), cudaMemcpyDeviceToHost));
    check(overflow == 0, "GPU retry buffer overflow (increase max_retry)");

    if (rt.num_retry > 0) {
        const int block = 128;
        unsigned int grid = (rt.num_retry + block - 1) / block;
        stage3_exact_kernel<<<grid, block>>>(
            gb.ctx, gb.d_retry, rt.num_retry, gb.d_stats, gb.d_example, gb.d_has_example
        );
        CUDA_CHECK(cudaGetLastError());
    }
    CUDA_CHECK(cudaEventRecord(e3));
    CUDA_CHECK(cudaEventSynchronize(e3));

    h_stats.resize(hd.num_tasks);
    CUDA_CHECK(cudaMemcpy(h_stats.data(), gb.d_stats, (size_t)hd.num_tasks * sizeof(DevTaskStats), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_example, gb.d_example, 6 * sizeof(int), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&h_has_example, gb.d_has_example, sizeof(unsigned int), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaEventRecord(e4));
    CUDA_CHECK(cudaEventSynchronize(e4));

    float ms1 = 0, ms2 = 0, ms3 = 0, ms4 = 0, mst = 0;
    CUDA_CHECK(cudaEventElapsedTime(&ms1, e0, e1));
    CUDA_CHECK(cudaEventElapsedTime(&ms2, e1, e2));
    CUDA_CHECK(cudaEventElapsedTime(&ms3, e2, e3));
    CUDA_CHECK(cudaEventElapsedTime(&ms4, e3, e4));
    CUDA_CHECK(cudaEventElapsedTime(&mst, e0, e4));
    rt.stage1_ms = ms1; rt.stage2_ms = ms2; rt.stage3_ms = ms3; rt.d2h_ms = ms4; rt.total_ms = mst;

    cudaEventDestroy(e0); cudaEventDestroy(e1); cudaEventDestroy(e2); cudaEventDestroy(e3); cudaEventDestroy(e4);
    return rt;
}

} // namespace

int main(int argc, char** argv) try {
    if (argc != 4 && argc != 5)
        throw runtime_error("usage: cross_cuda SIDE EXTRA CATALOG (or - to generate) [WARM_ITERS]");
    int n = stoi(argv[1]), extra = stoi(argv[2]);
    int warm_iters = (argc == 5) ? stoi(argv[4]) : 0;
    check(4 <= n && n <= 12 && 1 <= extra && extra <= n && warm_iters >= 0, "bad CLI");

    auto t_start = Clock::now();
    vector<Grid> grids;
    if (string(argv[3]) == "-") {
        grids = FullPlanes(n).enumerate(4);
    } else {
        ifstream in(argv[3]);
        check(bool(in), "open catalog");
        string line;
        while (in >> line) {
            check(int(line.size()) == n * 3, "row encoding");
            Grid g{};
            for (int r = 0; r < n; ++r) g[r] = uint16_t(stoul(line.substr(r * 3, 3), nullptr, 16));
            grids.push_back(g);
        }
    }
    int sizes[] = {0, 0, 0, 0, 0, 0, 0, 0, 380, 368, 1135, 1120, 4348};
    if (n >= 8) check(int(grids.size()) == sizes[n], "wrong catalog size");
    else check(string(argv[3]) == "-", "generate catalogs for small tests");
    check(!grids.empty() && is_sorted(grids.begin(), grids.end()) &&
          adjacent_find(grids.begin(), grids.end()) == grids.end(), "catalog not sorted and unique");
    (void)representatives(grids, n);

    auto t_prep0 = Clock::now();
    HostData hd(n, grids, extra);
    auto t_prep1 = Clock::now();

    cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    auto t_init0 = Clock::now();
    GpuBuffers gb;
    gb.alloc_and_upload(hd);
    CUDA_CHECK(cudaDeviceSynchronize());
    auto t_init1 = Clock::now();

    vector<DevTaskStats> h_stats;
    int h_example[6] = {};
    unsigned int h_has_example = 0;
    RunTimings cold_rt = run_gpu_once(hd, gb, h_stats, h_example, h_has_example);
    auto t_cold_end = Clock::now();

    double warm_sum_ms = 0, warm_min_ms = 1e30;
    RunTimings last_warm{};
    for (int w = 0; w < warm_iters; ++w) {
        vector<DevTaskStats> w_stats;
        int w_ex[6] = {};
        unsigned int w_has = 0;
        last_warm = run_gpu_once(hd, gb, w_stats, w_ex, w_has);
        warm_sum_ms += last_warm.total_ms;
        if (last_warm.total_ms < warm_min_ms) warm_min_ms = last_warm.total_ms;
    }

    cout << "n=" << n << " target=" << n * (2 * n - 1) + extra << " threads=GPU planes=" << grids.size()
         << " catalog=" << (string(argv[3]) == "-" ? "regenerated" : "input")
         << " near=search" << endl;

    DevTaskStats tot{};
    for (int t = 0; t < hd.num_tasks; ++t) {
        const auto& p = h_stats[t];
        cout << "x=" << (int)hd.task_x[t] << " y=" << (int)hd.task_y[t]
             << " matched=" << p.consistent << " valid=" << p.valid << " unresolved=" << p.left << "\n";
        tot.consistent += p.consistent;
        tot.center += p.center;
        tot.valid += p.valid;
        tot.nearCalls += p.nearCalls;
        tot.nearPass += p.nearPass;
        tot.deferred += p.deferred;
        tot.retries += p.retries;
        tot.restored += p.restored;
        tot.restoredValid += p.restoredValid;
        for (int i = 0; i < 4; ++i) tot.stage[i] += p.stage[i];
        tot.left += p.left;
    }
    check(tot.valid == tot.stage[0] + tot.stage[1] + tot.stage[2] + tot.stage[3] + tot.left, "incomplete accounting");
    if (n == 12) check(tot.consistent == 46349713 && tot.center == 18034537 && tot.restored == 1283531520,
                       "intersection totals differ from independent counts");

    cout << "matched=" << tot.consistent << " center=" << tot.center << " valid=" << tot.valid
         << " weighted_matched=" << tot.restored << " weighted_valid=" << tot.restoredValid
         << " pruned_z=" << tot.stage[2] << " pruned_y=" << tot.stage[1] << " pruned_x=" << tot.stage[0]
         << " pruned_central=" << tot.stage[3]
         << " near_calls=" << tot.nearCalls << " near_pass=" << tot.nearPass << " deferred=" << tot.deferred
         << " retries=" << tot.retries << " unresolved=" << tot.left << endl;
    if (tot.left) {
        cout << "INCONCLUSIVE first example (x,y,z,A,B,C):";
        for (int v : h_example) cout << " " << v;
        cout << endl;
    } else {
        cout << "PASS a(" << n << ") <= " << n * (2 * n - 1) + extra - 1 << endl;
    }

    double cold_total_s = chrono::duration<double>(t_cold_end - t_start).count();
    double prep_ms = chrono::duration<double, milli>(t_prep1 - t_prep0).count();
    double h2d_init_ms = chrono::duration<double, milli>(t_init1 - t_init0).count();
    cout << "seconds=" << cold_total_s << endl;
    cerr << fixed << setprecision(3)
         << "[GPU " << prop.name << " sm_" << prop.major << prop.minor << "] "
         << "pairs=" << hd.total_pairs << " valid=" << cold_rt.num_valid << " retries=" << cold_rt.num_retry
         << " | host_prep=" << prep_ms << "ms"
         << " cuda_init+h2d=" << h2d_init_ms << "ms"
         << " stage1=" << cold_rt.stage1_ms << "ms"
         << " stage2=" << cold_rt.stage2_ms << "ms"
         << " stage3=" << cold_rt.stage3_ms << "ms"
         << " d2h=" << cold_rt.d2h_ms << "ms"
         << " kernel_cold=" << cold_rt.total_ms << "ms"
         << " wall_cold=" << (cold_total_s * 1000.0) << "ms";
    if (warm_iters > 0) {
        cerr << " | warm_avg=" << (warm_sum_ms / warm_iters) << "ms"
             << " warm_min=" << warm_min_ms << "ms"
             << " (s1=" << last_warm.stage1_ms << " s2=" << last_warm.stage2_ms << " s3=" << last_warm.stage3_ms << ")";
    }
    cerr << endl;
    return tot.left ? 2 : 0;
} catch (const exception& ex) {
    cerr << ex.what() << endl;
    return 1;
}
