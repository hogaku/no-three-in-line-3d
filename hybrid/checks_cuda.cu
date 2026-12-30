// GPU correctness parity & anti-fail-open mutation tests for hybrid/cross_cuda.cu.
// Mirrors hybrid/checks.cpp (exhaustive n=4,5 point enumeration + n=12 witnesses/controls)
// and adds randomized & mutated violation-injection differential tests (CPU vs GPU).

#define HYBRID_TESTS
#include "cross.cpp"
#include <cuda_runtime.h>
#include <random>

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
        __host__ __device__ __forceinline__ unsigned row(int y) const {
        return (unsigned)((w[y >> 2] >> (16 * (y & 3))) & 65535u);
    }
    __host__ __device__ __forceinline__ void remove(const DevBits& o) {
        w[0] &= ~o.w[0]; w[1] &= ~o.w[1]; w[2] &= ~o.w[2];
    }
};

struct NearQuery {
    DevBits deny;
    int r, c, row, col, budget;
};

struct NearFrame {
    DevBits free;
    uint16_t rows, opts, orig, a_cur, b_cur;
    uint8_t r, used, slack, need, phase;
};

__device__ bool dev_near_run_test(
    int n, unsigned mask, const DevBits* ban,
    const DevBits& deny, int r0, int c0, int row0, int col0, int& budget
) {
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
        unsigned can = mask & ~deny.row(y) & ~(1u << c0);
        if (y != r0) free0.w[y >> 2] |= ((uint64_t)can) << (16 * (y & 3));
    }
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < i; ++j)
            free0.remove(ban[(int)taken[i] * (N * N) + (int)taken[j]]);

    NearFrame stack[N];
    int sp = -1;
    constexpr int PUSH_OK = 0, PUSH_PRUNED = 1, PUSH_FOUND = 2;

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
            fr.phase = 0; fr.a_cur = fr.opts; fr.b_cur = (uint16_t)(fr.a_cur & (fr.a_cur - 1));
        } else if (fr.need == 1 || fr.slack > 0) {
            fr.phase = 1; fr.a_cur = fr.opts; fr.b_cur = 0;
        } else {
            fr.phase = 3; fr.a_cur = 0; fr.b_cur = 0;
        }
        return PUSH_OK;
    };

    int init_res = push_node(mask ^ (1u << r0), free0, k, 1);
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
                bits = la | lb; shortfall = 0;
                f.b_cur &= (uint16_t)(f.b_cur - 1);
                has_child = true;
            } else {
                if (f.need == 1 || f.slack > 0) { f.phase = 1; f.a_cur = f.opts; }
                else f.phase = 3;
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
            f.phase = 3; bits = 0; shortfall = 1; has_child = true;
        } else {
            filled[f.r] = f.orig; --sp; continue;
        }
        if (has_child) {
            DevBits next = f.free;
            int idx = f.used;
            for (unsigned t = bits; t; t &= t - 1) {
                int p = (int)f.r * n + (__ffs(t) - 1);
                taken[idx++] = (uint8_t)p;
                for (int j = 0; j < f.used; ++j)
                    next.remove(ban[p * (N * N) + (int)taken[j]]);
            }
            filled[f.r] = f.orig | bits;
            int res = push_node(f.rows ^ (1u << f.r), next, idx, (int)f.slack - shortfall);
            if (res == PUSH_FOUND) return true;
            if (res == PUSH_PRUNED) filled[f.r] = f.orig;
        }
    }
    return false;
}

__global__ void near_batch_kernel(
    int n, unsigned mask, const DevBits* ban,
    const NearQuery* queries, int count, uint8_t* out_res, int* out_budget
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= count) return;
    NearQuery q = queries[tid];
    int b = q.budget;
    bool ok = dev_near_run_test(n, mask, ban, q.deny, q.r, q.c, q.row, q.col, b);
    out_res[tid] = ok ? 1 : 0;
    out_budget[tid] = b;
}

vector<pair<bool, int>> run_gpu_near_batch(const Engine& e, const vector<NearQuery>& queries) {
    vector<DevBits> h_ban((N * N) * (N * N));
    for (int i = 0; i < N * N; ++i)
        for (int j = 0; j < N * N; ++j)
            for (int w = 0; w < 3; ++w)
                h_ban[i * (N * N) + j].w[w] = e.ban[i][j].w[w];

    DevBits* d_ban = nullptr;
    NearQuery* d_q = nullptr;
    uint8_t* d_res = nullptr;
    int* d_bud = nullptr;
    int cnt = (int)queries.size();
    CUDA_CHECK(cudaMalloc(&d_ban, h_ban.size() * sizeof(DevBits)));
    CUDA_CHECK(cudaMalloc(&d_q, cnt * sizeof(NearQuery)));
    CUDA_CHECK(cudaMalloc(&d_res, cnt * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&d_bud, cnt * sizeof(int)));
    CUDA_CHECK(cudaMemcpy(d_ban, h_ban.data(), h_ban.size() * sizeof(DevBits), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_q, queries.data(), cnt * sizeof(NearQuery), cudaMemcpyHostToDevice));

    int block = 128, grid = (cnt + block - 1) / block;
    near_batch_kernel<<<grid, block>>>(e.n, e.mask, d_ban, d_q, cnt, d_res, d_bud);
    CUDA_CHECK(cudaGetLastError());
    CUDA_CHECK(cudaDeviceSynchronize());

    vector<uint8_t> h_res(cnt);
    vector<int> h_bud(cnt);
    CUDA_CHECK(cudaMemcpy(h_res.data(), d_res, cnt * sizeof(uint8_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_bud.data(), d_bud, cnt * sizeof(int), cudaMemcpyDeviceToHost));

    cudaFree(d_ban); cudaFree(d_q); cudaFree(d_res); cudaFree(d_bud);
    vector<pair<bool, int>> out(cnt);
    for (int i = 0; i < cnt; ++i) out[i] = {h_res[i] != 0, h_bud[i]};
    return out;
}

bool legal_pts(const vector<int>& s, int n) {
    const size_t sz = s.size();
    for (size_t i = 0; i < sz; ++i)
        for (size_t j = i + 1; j < sz; ++j)
            for (size_t k = j + 1; k < sz; ++k) {
                int a = s[i], b = s[j], c = s[k];
                if ((a % n - b % n) * (a / n - c / n) == (a % n - c % n) * (a / n - b / n))
                    return false;
            }
    return true;
}

void rec_pts(int first, int n, vector<int>& s, vector<Grid>& out) {
    if (int(s.size()) >= 2 * n - 1) {
        Grid g{};
        for (int p : s) g[p / n] |= 1 << (p % n);
        out.push_back(g);
        if (int(s.size()) == 2 * n) return;
    }
    for (int p = first; p < n * n; ++p) {
        s.push_back(p);
        if (legal_pts(s, n)) rec_pts(p + 1, n, s, out);
        s.pop_back();
    }
}

void test_exhaustive_small(int n) {
    vector<int> s;
    vector<Grid> all, full;
    rec_pts(0, n, s, all);
    for (auto& p : all) {
        int cnt = 0;
        for (auto r : p) cnt += popcount(r);
        if (cnt == 2 * n) full.push_back(p);
    }
    sort(full.begin(), full.end());
    auto e = make_unique<Engine>(n, full, 1);
    mt19937 rng(1234);

    vector<NearQuery> qs;
    vector<bool> refs, cpus;
    for (int r = 0; r < n; ++r) for (int c = 0; c < n; ++c)
    for (int a = 0; a < (1 << n); ++a) if (popcount(unsigned(a)) == 2)
    for (int b = 0; b < (1 << n); ++b) if (popcount(unsigned(b)) == 2 && ((a >> c) & 1) == ((b >> r) & 1)) {
        vector<Grid> pool;
        for (auto& g : all) if (g[r] == a && transform(g, n, 1)[c] == b) pool.push_back(g);
        for (int j = 0; j < 40; ++j) {
            Bits deny{};
            for (int i = 0; i < n * n; ++i) if (rng() % 40 < unsigned(j)) deny.add(i % n, i / n);
            bool ref = any_of(pool.begin(), pool.end(), [&](auto& g) {
                for (int h = 0; h < n; ++h) if (g[h] & deny.row(h)) return false;
                return true;
            });
            Engine::Near cpu_solver{*e, n}; cpu_solver.budget = -1; bool cpu = cpu_solver.run(deny, r, c, a, b);
            check(ref == cpu, "CPU near oracle mismatch");
            NearQuery q{};
            for (int w = 0; w < 3; ++w) q.deny.w[w] = deny.w[w];
            q.r = r; q.c = c; q.row = a; q.col = b; q.budget = -1;
            qs.push_back(q);
            refs.push_back(ref);
            cpus.push_back(cpu);
        }
    }
    auto gpus = run_gpu_near_batch(*e, qs);
    int pos = 0, neg = 0;
    for (size_t i = 0; i < qs.size(); ++i) {
        check(gpus[i].first == refs[i] && gpus[i].first == cpus[i], "GPU near oracle disagrees on small n");
        pos += refs[i]; neg += !refs[i];
    }
    check(pos && neg, "need both positive and negative cases");
    cout << "GPU n=" << n << " cases=" << qs.size() << " positive=" << pos << " negative=" << neg << " PASS" << endl;
}

void test_twelve_witness_and_mutations() {
    int n = 12;
    vector<Grid> grids;
    ifstream in("../results/full-12.txt");
    string line;
    while (in >> line) {
        Grid g{};
        for (int j = 0; j < n; ++j) g[j] = stoul(line.substr(j * 3, 3), nullptr, 16);
        grids.push_back(g);
    }
    check(grids.size() == 4348, "missing boards");
    auto e = make_unique<Engine>(n, grids, 1);

    // 1. Exact 4348 witnesses (23 pts -> true) & 4348 controls (22 pts -> false)
    vector<NearQuery> qs;
    vector<bool> expected;
    int idx = 0;
    for (auto& g : grids) {
        auto t = transform(g, 12, 1);
        int r = idx % 12, c = (idx / 12) % 12;
        Bits deny{};
        int removed = 0;
        for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j) {
            if (!((g[i] >> j) & 1)) deny.add(j, i);
            else if (!removed && i != r && j != c) { deny.add(j, i); removed = 1; }
        }
        NearQuery q1{};
        for (int w = 0; w < 3; ++w) q1.deny.w[w] = deny.w[w];
        q1.r = r; q1.c = c; q1.row = g[r]; q1.col = t[c]; q1.budget = -1;
        qs.push_back(q1); expected.push_back(true);

        // Mutate: inject 1 extra violation (remove second valid point -> 22 pts -> MUST be false)
        for (int i = 0; i < 12 && removed < 2; ++i) for (int j = 0; j < 12 && removed < 2; ++j)
            if (((g[i] >> j) & 1) && !(deny.row(i) & (1u << j)) && i != r && j != c) {
                deny.add(j, i); ++removed;
            }
        NearQuery q2{};
        for (int w = 0; w < 3; ++w) q2.deny.w[w] = deny.w[w];
        q2.r = r; q2.c = c; q2.row = g[r]; q2.col = t[c]; q2.budget = -1;
        qs.push_back(q2); expected.push_back(false);
        ++idx;
    }
    auto gpus = run_gpu_near_batch(*e, qs);
    for (size_t i = 0; i < qs.size(); ++i)
        check(gpus[i].first == expected[i], "GPU n=12 witness/control mismatch");
    cout << "GPU n=12 witnesses=4348 controls=4348 PASS" << endl;

    // 2. Randomized mutation & budget=96 differential test (CPU vs GPU exact result + exact remaining budget)
    mt19937 rng(20261230);
    vector<NearQuery> mqs;
    vector<pair<bool, int>> cpu_out;
    for (int t = 0; t < 2000; ++t) {
        const auto& g = grids[rng() % grids.size()];
        auto tr = transform(g, 12, 1);
        int r = rng() % 12, c = rng() % 12;
        Bits deny{};
        int density = 40 + (rng() % 80); // 40..119 denied cells out of 144
        for (int i = 0; i < 144; ++i) if ((int)(rng() % 144) < density) deny.add(i % 12, i / 12);
        int bud = (t % 2 == 0) ? 96 : -1;
        Engine::Near solver{*e, 12};
        solver.budget = bud;
        bool ok = solver.run(deny, r, c, g[r], tr[c]);
        cpu_out.push_back({ok, solver.budget});
        NearQuery q{};
        for (int w = 0; w < 3; ++w) q.deny.w[w] = deny.w[w];
        q.r = r; q.c = c; q.row = g[r]; q.col = tr[c]; q.budget = bud;
        mqs.push_back(q);
    }
    auto gpu_out = run_gpu_near_batch(*e, mqs);
    int pos = 0, neg = 0, def_cnt = 0;
    for (size_t i = 0; i < mqs.size(); ++i) {
        check(gpu_out[i].first == cpu_out[i].first && gpu_out[i].second == cpu_out[i].second,
              "GPU vs CPU differential mismatch on randomized n=12 near query");
        if (cpu_out[i].first) {
            if (cpu_out[i].second == 0) ++def_cnt; else ++pos;
        } else ++neg;
    }
    check(pos > 0 && neg > 0 && def_cnt > 0, "randomized suite should cover pass, fail, and deferred");
    cout << "GPU n=12 randomized/mutated differential cases=2000 (pass=" << pos
         << " fail=" << neg << " deferred=" << def_cnt << ", exact budget parity) PASS" << endl;
}

} // namespace

int main() try {
    test_exhaustive_small(4);
    test_exhaustive_small(5);
    test_twelve_witness_and_mutations();
    return 0;
} catch (const exception& ex) {
    cerr << ex.what() << endl;
    return 1;
}
