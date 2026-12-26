#!/usr/bin/env bash
# On Linux with GCC, AVX2, little-endian, 8 GiB or more RAM. No network needed.
set -euo pipefail
cd "$(dirname "$0")"
threads=${THREADS:-8}
export OMP_NUM_THREADS=$threads LC_ALL=C
out=$(mktemp -d "${TMPDIR:-/tmp}/grid12.XXXXXXXX")
echo "Storing generated data, logs and tools in $out"
exe=(g++ -std=c++20 -O3 -march=native -pthread)
"${exe[@]}" checks.cpp -o "$out/test"
"$out/test"
(cd nofull && python3 relax.py)
if [ -z "${NEAR_BIN:-}" ]; then
  "${exe[@]}" nofull/near.cpp -o "$out/near"
  (cd "$out"; ./near 36 binary > generate.log; cat near??.bin > all.bin)
  bin="$out/all.bin"
else
  bin=$(realpath "$NEAR_BIN")
fi
echo "de23c3f6ef158289f2e7b78fe5cf787a7d2b886f2f31f45005ff489baca58910  $bin" | sha256sum -c -
"${exe[@]}" nofull/audit_near.cpp -o "$out/check-catalog"
"$out/check-catalog" < "$bin"
"${exe[@]}" recount.cpp -o "$out/recount"
"$out/recount" "$threads" | tee "$out/count.log"
"${exe[@]}" cross.cpp -o "$out/check"
for n in 9 10 11; do "$out/check" "$n" 1 "$threads" - > "$out/regenerated-$n.log"; done
"$out/check" 12 1 "$threads" - "$bin" | tee "$out/regenerated-12.log"
python3 audit.py "$out"/regenerated-*.log
"${exe[@]}" -fopenmp -DPACKED independent/cross.cpp -o "$out/packed"
"$out/packed" 1 "$bin" < ../results/full-12.txt 2> "$out/packed.log" | sort > "$out/remaining.txt"
cmp "$out/remaining.txt" independent/packed-residual.txt
"${exe[@]}" -DTRACE_FINAL independent/residual.cpp -o "$out/residual"
"$out/residual" "$bin" "$out/remaining.txt" < ../results/full-12.txt > "$out/last22.csv"
cmp "$out/last22.csv" independent/last22.csv
"${exe[@]}" -fopenmp -DNEAR independent/cross.cpp -o "$out/near-test"
"$out/near-test" 3 < ../results/full-12.txt > "$out/alt.txt" 2> "$out/alt.log"
test ! -s "$out/alt.txt"
grep 'valid 5639103 near 6 residual 0$' "$out/alt.log"
echo "PASS for 276 with both programs, and for 278 without a 23-point catalog."
