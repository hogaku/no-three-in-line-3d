# Learning Log: Porting the 3D No-Three-in-Line Verifier to CUDA

- **Date:** 2026-12-30
- **Hardware:** WhiteRobot — NVIDIA GeForce RTX 3070 Ti (8 GB VRAM, `sm_86`), 16-core host CPU, 64 GB RAM, Windows 11 + WSL2 Ubuntu-24.04
- **Toolchain:** `g++ 13.3.0`, `nvcc 12.0.140` (`nvidia-cuda-toolkit` via Ubuntu apt), `-O3 -arch=sm_86 -std=c++20`

## 1. Problem & Motivation

The CPU verifier `hybrid/cross.cpp` checks millions of independent `(x, y, z, A, B, C)` plane triples. Inspired by the idea of treating a GPU as a massively parallel pool of slower cores, we ported the verifier to CUDA (`hybrid/cross_cuda.cu`) while requiring **exact numerical and verdict parity** with the CPU reference (zero fail-open shortcuts).

## 2. What Was Built & Why

- **3-stage compacting pipeline (`hybrid/cross_cuda.cu`):** Separating Stage 1 (uniform `impose` + `overlap` filter) from Stage 2 (bounded `budget = 96` DFS) and Stage 3 (exact unbounded DFS) avoids idle warp lanes during filtering and keeps each stage dense.
- **Iterative `Near::solve`:** Rewrote recursive 2D near-full backtracking with a 12-frame stack (`480 B/thread`) matching CPU MCV row selection and budget accounting identically.
- **Parity & mutation test suite (`hybrid/checks_cuda.cu`):** Verified 74,216 GPU vs CPU `Near` oracle cases (exhaustive `n = 4, 5`, 4,348 `n = 12` 23-point witnesses + 4,348 22-point controls, and 2,000 randomized/mutated `n = 12` queries with exact remaining-budget parity), plus end-to-end `n = 4..12` runs including `INCONCLUSIVE` (`n = 4, extra = 1`, 3 unresolved triples).

## 3. Measured Before / After (WhiteRobot)

Note: WhiteRobot was running background CPU-only SAT jobs (`load avg ~16.5` on 16 cores; GPU utilization `0%`), and CPU runs used `nice -n 10` per host rules. The repo's recorded idle 8-thread CPU logs (`hybrid/regenerated-*.log`) are included for reference.

| Case | Valid Triples | CPU 1T (WR) | CPU 4T (WR) | CPU 8T (repo ref) | GPU Cold (incl. init) | GPU Warm (min) | Warm Speedup vs 1T / 4T |
|---|---:|---:|---:|---:|---:|---:|---:|
| `n=8, extra=1` | 49,375 | 0.680 s | 0.398 s | — | 1.103 s | **0.048 s** | **14.3x / 8.4x** |
| `n=9, extra=1` | 27,902 | 1.126 s | 0.331 s | 0.141 s | 1.426 s | **0.042 s** | **26.8x / 7.9x** |
| `n=10, extra=1` | 317,133 | 20.806 s | 6.679 s | 2.425 s | **2.014 s** | **0.987 s** | **21.1x / 6.8x** |
| `n=11, extra=1` | 216,363 | 44.222 s | 13.811 s | 6.165 s | **3.246 s** | **2.114 s** | **20.9x / 6.5x** |
| `n=12, extra=3` (`a(12)<=278`) | 5,639,103 | — | 192.147 s | — | **41.709 s** | **38.572 s** | **— / 5.0x** |

All cases produced **zero diff** across every `(x, y)` block and all 14 aggregate counters.

## 4. Explaining the Numbers

Where time goes on `n = 12, extra = 3` (46,349,713 consistent triples, 5,639,103 valid triples, 154,322 retries):
- **Host prep + CUDA init + H2D:** `1.22 s` (2.9%) — fixed `~0.6-1.0 s` WSL2 WDDM context init dominates `n <= 9` cold runs, but becomes negligible at `n >= 10`.
- **Stage 1 (7.26M pairs -> 46.3M triples -> 5.64M valid):** **`0.98 s`** (2.4%) — uniform bitset work, ~47M triple checks/sec.
- **Stage 2 (5.64M valid triples, `budget = 96`):** **`11.71 s`** (28.1%).
- **Stage 3 (154,322 retries, unbounded DFS):** **`25.57-27.54 s`** (66.0%) — just 2.7% of valid triples consume two-thirds of GPU time.

Why speedup is `5x-21x` rather than `100x+`:
1. **Warp divergence in backtracking DFS:** Inside a 32-thread warp, one hard DFS instance holds 31 finished lanes idle.
2. **Per-thread local-memory footprint:** `DevBlock3` (864 B) + `NearFrame[12]` (480 B) spills to L1/L2-backed local memory, capping occupancy.
3. **Cold-start amortization:** WSL2 CUDA initialization adds `~0.6-1.0 s` per process, so GPU wins end-to-end only when work exceeds ~1 s (`n >= 10`).

## 5. Key Takeaways

- **Compact between uniform and divergent phases:** Splitting Stage 1 / Stage 2 / Stage 3 made the uniform filter sub-second even at `n = 12` (46.3M triples in 0.98 s) and isolated the divergence bottleneck clearly.
- **Anti-fail-open buffer checks pay off immediately:** Our first `n = 12` run tripped the `d_retry` overflow check cleanly instead of silently dropping retries and falsely printing `PASS`.
- **Next leverage point if accelerating `n = 12, extra = 1`:** Porting the `all.bin` near-full lookup table (bitset scan, zero backtracking) to GPU would replace Stage 2/3 DFS with uniform memory scans, removing the warp-divergence bottleneck.
