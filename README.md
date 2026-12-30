# Upper bound a(12) <= 276 for no-three-in-line in the 12 x 12 x 12 grid

[![OEIS](https://img.shields.io/badge/OEIS-A399138-orange.svg)](https://oeis.org/A399138)
[![Lean](https://img.shields.io/badge/Lean-4.24.0-blue.svg)](lean/)
[![Verify](https://github.com/hogaku/no-three-in-line-3d/actions/workflows/verify-light.yml/badge.svg)](https://github.com/hogaku/no-three-in-line-3d/actions/workflows/verify-light.yml)
[![Code: MIT](https://img.shields.io/badge/code-MIT-green.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25668039.svg)](https://doi.org/10.5281/zenodo.25668039)

## Summary

Let a(n) be the maximum number of points of the integer grid {0, ..., n-1}^3 such that no three distinct chosen points are collinear, where collinearity is the ordinary collinearity of points in R^3 (not modulo n). This is [OEIS A399138](https://oeis.org/A399138).

This repository gives a formal Lean 4.24.0 proof that **a(12) <= 276**, together with two independent C++20 verification programs and a rational certificate showing that linear relaxations based on single planes cannot prove a(12) <= 275.

| Item | Value |
|---|---|
| Grid | 12 x 12 x 12 |
| Trivial general upper bound | 2n^2 = 288 (each of the n^2 axis-parallel lines carries at most two points) |
| Known lower bounds | >= 179 (Rui Chen's 179-point configuration, [a399138_2.txt](https://oeis.org/A399138/a399138_2.txt), submitted as a proposed edit to [OEIS A399138](https://oeis.org/A399138) on 2026-12-20 and not yet approved; verified here by checking all 939,929 triples) |
| Proved upper bound | **a(12) <= 276** |
| Single-plane LP relaxation barrier | 276, with an exact rational certificate |

The theorem gives an upper bound only. It does not claim that 276 points can be placed, that a(12) <= 275, or anything about historical priority. No external peer review or independent reproduction is claimed.

## Theorem

**Theorem.** a(12) <= 276.

The formal statement is `FullPlanes.a12_le_276` in [`lean/Bound276.lean`](lean/Bound276.lean):

```lean
theorem a12_le_276 (S : List Point) (nd : S.Nodup)
    (grid : ∀ p ∈ S, InGrid 12 p) (nt : NoThreeCollinear S) : S.length ≤ 276
```

[`lean/Audit276.lean`](lean/Audit276.lean) restates the same result as `boundInCoordinates : OrdinaryCubeBound 12 276`, written out using only the coordinate ranges, distinctness, and the vanishing of the cross product (q - p) x (r - p) for every three distinct points. The input is an arbitrary finite list of points; no symmetry of the point set, and no correctness of any search or enumeration, is assumed.

Definitions used (from `lean/NoThreeInCube.lean`):

- `Point := Int × Int × Int`
- `InGrid n p`: each coordinate of p lies in {0, ..., n-1}.
- `Collinear a b c`: the three components of (b - a) x (c - a) are zero.
- `NoThreeCollinear S`: no three distinct members of S are collinear.

## Highlights

- **No symmetry assumption.** The bound a(12) <= 276 holds for every subset of the grid.
- **Barrier for single-plane relaxations.** An exact rational certificate shows that the uniform fractional weight 23/144 on legal 23-point planar boards satisfies every linear inequality that holds on a single planar restriction, including oblique planes, with total 276. `relax.py` checks the certificate on the axis-parallel 12 x 12 boards; the extension to arbitrary planes (by projection) and to line capacities is the short argument in [`hybrid/VERIFY.md`](hybrid/VERIFY.md) and [`hybrid/nofull/README.md`](hybrid/nofull/README.md). Linear relaxations built only from such single-plane inequalities therefore cannot reach a bound of 275 or less. This is a limitation result about that relaxation only; it is not a construction of 276 points. See [`hybrid/nofull/uniform23.txt`](hybrid/nofull/uniform23.txt) and [`hybrid/nofull/relax.py`](hybrid/nofull/relax.py).
- **Formal proof plus independent checks.** The bound is proved in Lean 4.24.0 using core Lean only (no Mathlib), and is checked separately by two independent C++20 implementations in [`hybrid/`](hybrid/).

## Proof overview

1. Each axis-perpendicular section of the grid has at most 24 points. A section with 24 points is called full. If some direction has no full section, that direction sums to at most 12 x 23 = 276 points. Hence any set of 277 or more points has a full section in each of the three directions.
2. In each direction choose a full section nearest the centre. Reflections and a permutation of the axes put the three chosen indices in the order 0 <= x <= y <= z <= 5, with 5 closest to the centre (56 triples). No full section in the same direction lies strictly closer to the centre. This symmetry reduction is applied to the whole point set; the set itself need not be symmetric.
3. The three chosen full sections must agree on their intersection lines. For each compatible triple, forbidden cells are propagated to the other sections, and each section is given capacity 24, 23 or 22 according to whether a compatible full or 23-point section can still exist. With f sections of capacity 24 (including the fixed one) and b sections of capacity 22 in one direction, that direction sums to at most 276 + f - b. A triple is rejected if f <= b in at least one direction.
4. The finite check enumerates all compatible triples and rejects every one of them, so no set of 277 points exists. [`lean/README276.md`](lean/README276.md) (Japanese) and [`hybrid/VERIFY.md`](hybrid/VERIFY.md) (English) describe the argument in more detail.

## Quick check (about 5 seconds)

These checks inspect the packaged files and recorded data. They need only a SHA-256 tool, Python 3.10 or later, and a C++20 compiler. None of them alone establishes the upper bound. Their scope is limited:

- `SHA256SUMS` checks the integrity of the 42 files in `lean/` against a checksum list stored in the same repository. It does not cover `hybrid/` or `results/`.
- `relax.py` checks the rational certificate described under Highlights.
- `audit.py` recomputes the intersection-matching counts from the recorded planar catalogs and compares them with the totals in the recorded logs. It relies on those catalogs and does not rerun the three-dimensional elimination.
- `checks.cpp` is a set of unit tests of functions used by `cross.cpp`.

```bash
(cd lean && sha256sum -c SHA256SUMS)        # macOS: shasum -a 256 -c SHA256SUMS
(cd hybrid/nofull && python3 relax.py)      # rational certificate for the relaxation barrier
(cd hybrid && python3 audit.py regenerated-*.log)   # signature counts and totals of the recorded runs
g++ -std=c++20 -O3 -pthread hybrid/checks.cpp -o /tmp/hybrid_checks && (cd hybrid && /tmp/hybrid_checks)
```

Expected output:

- `SHA256SUMS`: every line ends with `OK` (42 files).
- `relax.py`: `PASS 168 planes, total probability 1, all 144 marginals equal 23/144` (21 support boards x 8 symmetries) and `Fractional objective over 12x12x12 = 276`.
- `audit.py`: one `PASS ... signatures and log totals` line for each of `regenerated-9.log` to `regenerated-12.log`.
- `checks.cpp`: four lines ending in `PASS`.

The same quick checks run on every push in [GitHub Actions](.github/workflows/verify-light.yml).

## Full verification

### Lean proof

Requirements: Linux x86-64 or WSL2, Bash, Lean 4.24.0 with the bundled `leanc`. Mathlib, external solvers, C++ and Python are not needed. The full run is heavy: in an earlier concurrent build (`lean/verification276.txt`), the 24-point catalog comparison took about 8 minutes and the cube check about 11.5 minutes; a sequential `check276.sh` run takes about 15.4 minutes on the machine below, so use a machine with ample memory and CPU. The temporary build directory must allow execution, because the script loads the shared library `Main.so` from it; set `TMPDIR` if `/tmp` is mounted `noexec`. With `elan`, the toolchain is selected by `lean/lean-toolchain`.

```bash
cd lean
JOBS=12 bash check276.sh
```

The script copies the sources into a fresh temporary directory and rebuilds everything from source. On success the last line is `PASS: OrdinaryCubeBound 12 276` followed by the elapsed time. `bash check276.sh --logic` checks only the general lemmas and auxiliary examples and does **not** verify the bound 276.

### Independent verification (C++)

The computational verification is separate from the Lean proof. `hybrid/check.sh` regenerates the catalogs, checks and recounts the 23-point boards, runs both cube checkers, and compares outputs with the recorded files. It expects Linux x86-64 with AVX2, GCC 13 with OpenMP, and Python 3.10 or later, and is memory- and CPU-intensive (8 GiB or more of RAM, and an executable temporary directory with about 1 GiB free). The thread count can be set with `THREADS` (default 8), and `NEAR_BIN=/path/to/all.bin bash check.sh` reuses an existing 23-point catalog.

```bash
cd hybrid
bash check.sh
```

On success the last line is `PASS for 276 with both programs, and for 278 without a 23-point catalog.`

## Measured reproduction environment and runtimes

Measured in a clean sequential run on a Linux x86-64 machine. [`lean/verification276.txt`](lean/verification276.txt) is the log of an earlier fresh build in which the two expensive checks ran concurrently; its axiom results agree with the sequential `check276.sh` run.

| Item | Value |
|---|---|
| Environment | Ubuntu 24.04 (WSL2, Linux x86-64), 32 GiB RAM, 8 threads |
| Toolchain | Lean 4.24.0; g++ (C++20, AVX2, OpenMP); Python 3 |
| `lean/SHA256SUMS` | 42/42 OK |
| `lean/check276.sh` | 922 s (about 15.4 min); `PASS: OrdinaryCubeBound 12 276`; 17/17 axiom checks passed; 0 `sorryAx` |
| `hybrid/check.sh` | 454 s (about 7.6 min); `PASS for 276 with both programs, and for 278 without a 23-point catalog.` |

## Repository layout

| Path | Contents |
|---|---|
| `lean/` | Lean 4.24.0 formal proof (core Lean only, no Mathlib). Main files: `Bound276.lean` (final theorem), `Audit276.lean` (coordinate restatement and axiom audit), `Assemble276.lean`, `CrossProof.lean`, `Normalize.lean`, `CatalogProof.lean` and `NearProof.lean` (completeness of the 24-point and 23-point planar catalogs), `CheckPool12.lean` (re-enumerates the 4,348 full 24-point boards inside Lean and compares the whole sorted list with `Pool12.lean`), `Run276.lean` (the finite cube check). `Regression276.lean` holds auxiliary examples that are not premises of the theorem. |
| `lean/check276.sh` | Rebuilds everything from source in a fresh temporary directory and checks the final theorem and the axiom audit. |
| `lean/verification276.txt` | Recorded verification log, including every `#print axioms` result. |
| `lean/SHA256SUMS` | SHA-256 checksums of the 42 files in `lean/` belonging to this proof package. |
| `lean/README276.md` | Japanese notes on the proof structure and trust base. |
| `lean/LICENSE-Usta` | MIT license of reused Lean code by Ümit Kaan Usta (see License and Acknowledgments). |
| `hybrid/` | Independent computational verification in C++20, with two implementations (`cross.cpp` and `independent/`), catalog checks (`nofull/`, `recount.cpp`), unit tests (`checks.cpp`), a log audit (`audit.py`), and recorded logs. `hybrid/check.sh` reruns all of it. (`hybrid/README.md`, `hybrid/nofull/README.md`, and `hybrid/independent/README.md` are in Japanese.) |
| `hybrid/nofull/uniform23.txt`, `hybrid/nofull/relax.py` | Rational certificate, and its checker, showing that the uniform fractional weight 23/144 on legal 23-point boards satisfies the single-plane linear constraints with total 276. |
| `hybrid/VERIFY.md` | English note on the computational argument. |
| `planes.hpp`, `triples.hpp` | Headers used by the C++ verifiers. |
| `results/full-9.txt` ... `results/full-12.txt` | Catalogs of full (2n-point) planar boards, one board per line, read by the C++ and Python checkers. |
| `.github/workflows/verify-light.yml` | GitHub Actions workflow that runs the quick checks. |

## Trust boundary

Recorded in [`lean/verification276.txt`](lean/verification276.txt):

```text
'FullPlanes.assemble276' depends on axioms: [propext, Classical.choice, Quot.sound]
'FullPlanes.verifiedPool12' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
'FullPlanes.Cross.scan276' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
'FullPlanes.a12_le_276' depends on axioms: [propext,
 Classical.choice,
 Lean.ofReduceBool,
 Lean.trustCompiler,
 Quot.sound]
'boundInCoordinates' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
```

The general reasoning uses only `propext`, `Classical.choice` and `Quot.sound`. The two large finite computations, `FullPlanes.verifiedPool12` (`CheckPool12.lean`) and `FullPlanes.Cross.scan276` (`Run276.lean`), use `native_decide`, which is why the final theorem also depends on `Lean.ofReduceBool` and `Lean.trustCompiler`. (`Regression276.lean` also uses `native_decide`, but its examples are not premises of the theorem.) The proof is therefore formal, but it trusts the Lean compiler and runtime in addition to the Lean kernel; it is not a fully kernel-reduced proof. This includes the C code that Lean generates, the bundled C compiler `leanc`, and the shared library `Main.so` that is loaded at run time. The sources use no `implemented_by`, `extern` or `unsafe`. The audit in `Audit276.lean` fails if any declaration depends on `sorryAx` or on an axiom outside these allow-lists; the recorded log shows 17 of 17 axiom checks passed.

Because of this, the independent C++20 verification in `hybrid/` is included as a separate check of the same bound, with its own trust base (the C++ programs, compiler, runtime and hardware). The two C++ implementations are separate programs, but they share the planar catalog data.

An optional CUDA port (`hybrid/cross_cuda.cu`) is also provided as an independent GPU cross-check; the canonical verification remains the CPU C++ verifiers plus the formal Lean 4 proof, and the code state referenced by the paper is pinned at tag [`paper-v1`](../../tree/paper-v1).

## Approach and AI disclosure

Inspired by human memory, recall, and reasoning over knowledge, the investigation tracked proven bounds, open gaps, and method barriers separately when choosing the next proof step. Computer-assisted search was used to construct the proof and the verification programs, and AI coding assistants were used in writing code and text. Correctness rests only on the formal Lean 4 proof and on the independent verification programs, which anyone can rerun.

## License and Acknowledgments

Released under the MIT License; see [`LICENSE`](LICENSE). The reused files listed below remain under the MIT license of Ümit Kaan Usta.

- Ümit Kaan Usta, [no-three-in-cube](https://github.com/umitkaanusta/no-three-in-cube/tree/bdbff548850e579f5e3124190b2b1d0ad6517272/lean) (commit `bdbff548850e579f5e3124190b2b1d0ad6517272`, MIT; [preprint](https://hexagonmath.org/2612.03406v1)): prior upper bounds on sides 9 to 11 via parallel full layers, and four reused foundational Lean files (`NoThreeInCube.lean`, `Planes.lean`, `Coverage.lean`, `Layers.lean`) plus `lean-toolchain`, under [`lean/LICENSE-Usta`](lean/LICENSE-Usta).
- Lee Jaewoo, [A399138-upper-bounds](https://github.com/jaewoolee013/A399138-upper-bounds/blob/42201f25486c160783618861deb2572f7a91c7ac/README.md): the use of full planes fixed in orthogonal directions, as described in [`hybrid/README.md`](hybrid/README.md).
- ArtificialZeng, [FourLayers, record 016](https://github.com/ArtificialZeng/AI-Has-Taste/blob/6f46223f8687f022177b02005b5c314b04dfdc76/studies/FourLayers/README.md#L53-L67): the idea of using full planes in all three directions.

Author: Kohei Ogawa.
