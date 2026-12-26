#!/usr/bin/env bash
# From source only. Linux x86-64 / WSL2; Lean 4.24.0, no Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
case "${1:-all}" in
  all|--logic) mode=${1:-all} ;;
  *) echo "Usage: bash check276.sh [all|--logic]" >&2; exit 2 ;;
esac
jobs=${JOBS:-12}
[[ "$jobs" =~ ^[1-9][0-9]*$ ]] || { echo "Invalid JOBS" >&2; exit 2; }
version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.24.0,"* ]] || { echo "Lean 4.24.0 required" >&2; exit 2; }
rt=(Planes Coverage NoThreeInCube Layers Geo Five Profile Bans Capacity Catalog Near Space CrossCodes CrossIndex CrossBan CrossTest)
proof=(Pool12 NearMasks Exact Columns CatalogProof NearRows NearCap Reflections NearProof Normalize CrossBanProof CrossIndexProof CrossQuota CrossGeo CrossProof Assemble276)
work=$(mktemp -d "${TMPDIR:-/tmp}/cube276.XXXXXXXX")
echo "Build directory $work"
cp lean-toolchain "$work/"
for mod in "${rt[@]}" "${proof[@]}" Regression276 CheckPool12 Run276 Bound276 Audit276; do
  cp "$src/$mod.lean" "$work/"
done
cd "$work"
export LEAN_PATH=.
compile_module() {
  local name="$1"
  shift
  echo "[${SECONDS}s] $name"
  lean -j"$jobs" -DwarningAsError=true -o "$name.olean" "$@" "$name.lean"
}
for mod in "${rt[@]}"; do compile_module "$mod" -c "$mod.c"; done
leanc -DLEAN_EXPORTING -O3 -fPIC -shared -o Main.so *.c
for mod in "${proof[@]}"; do compile_module "$mod"; done
compile_module Regression276 --load-dynlib=./Main.so
if [[ "$mode" == --logic ]]; then
  echo "Only general lemmas and examples checked. The bound 276 has NOT been checked in this mode."
  exit 0
fi
compile_module CheckPool12 --load-dynlib=./Main.so
compile_module Run276 --load-dynlib=./Main.so
compile_module Bound276
compile_module Audit276
echo "PASS: OrdinaryCubeBound 12 276 (${SECONDS}s)"
