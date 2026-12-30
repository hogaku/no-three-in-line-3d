# ADR 0001: CUDA Port of the 3D No-Three-in-Line Verifier

- **Date:** 2026-12-30
- **Status:** Accepted (Experimental)
- **Scope:** `hybrid/cross_cuda.cu`, `hybrid/checks_cuda.cu` (CPU verifier `hybrid/cross.cpp` and Lean proof untouched)

## Context

`hybrid/cross.cpp` verifies upper bounds on ordinary (non-periodic) no-three-in-line subsets of `{0, ..., n-1}^3` by enumerating compatible triples of planar full sets `(A, B, C)` across three orthogonal planes `(x, y, z)` and ruling out completions via 3D collinearity bans and 2D near-full DFS (`Near::solve`). Each `(x, y, A, B)` pair and each valid `(x, y, z, A, B, C)` triple is completely independent, making the workload a natural candidate for GPU parallelization under the "massively parallel slow-core" model.

## Decision

1. **Keep the CPU verifier untouched** and add a standalone CUDA port (`hybrid/cross_cuda.cu`) plus a dedicated GPU differential/mutation test suite (`hybrid/checks_cuda.cu`).
2. **Use a 3-stage compacting GPU pipeline** instead of a single flat kernel:
   - **Stage 1 (`stage1_filter_kernel`):** One thread per `(x, y, A, B)` pair via binary search over a compact prefix-sum offset table (`pair_off`). Imposes 3D collinearity bans for `(A, B)`, counts exact intersection statistics, filters `C` planes by bitset overlap, and compacts surviving valid triples into a device buffer.
   - **Stage 2 (`stage2_budget96_kernel`):** One thread per valid triple. Imposes `(A, B, C)` bans and runs bounded `Near::solve` (`budget = 96`) across `z, y, x`, compacting unresolved triples into a retry buffer.
   - **Stage 3 (`stage3_exact_kernel`):** One thread per retry triple. Runs unbounded `Near::solve` (`budget = -1`) and the closest-to-centre (`central = true`) check.
3. **Iterative `Near::solve` on device:** Mirror CPU `Engine::Near::solve` with an explicit fixed-size frame stack (`NearFrame[12]`) so there is no device recursion overhead and DFS traversal order and `budget` exhaustion match CPU bit-for-bit.
4. **Anti-fail-open guards:**
   - Device output buffer allocations (`d_valid`, `d_retry`) check bounds via an explicit `d_overflow` flag; any overflow aborts with a non-zero exit code rather than dropping triples.
   - Exact accounting check (`valid == pruned_z + pruned_y + pruned_x + pruned_central + unresolved`) and `n = 12` independent intersection totals check are preserved verbatim.
5. **CI Policy:** Keep `verify-light.yml` unchanged (GitHub-hosted Ubuntu runners have no GPU). GPU binaries are built and verified locally on CUDA-capable hosts (`nvcc -O3 -arch=sm_86 -std=c++20`).

## Consequences

- **Exact parity:** All 14 aggregate counters, per-`(x, y)` counts, `PASS` / `INCONCLUSIVE` verdicts, and exit codes match `hybrid/cross.cpp` identically across `n = 4..11` (`extra = 1, 2`) and `n = 12` (`extra = 3`).
- **Speedup profile:** Large speedups on medium/large grids (`~21x` vs 1-thread CPU and `5x-6.8x` vs 4-thread CPU on `n = 10..12`), while cold startup (`~0.6-1.0s` CUDA init on WSL2 WDDM) dominates tiny grids (`n <= 9`).
- **Known limitation:** `n = 12, extra = 1` without the precomputed 23-point binary catalog (`all.bin`) remains dominated by deep backtracking DFS divergence in Stage 3; adding GPU support for the `all.bin` lookup table is a straightforward follow-up if needed.
