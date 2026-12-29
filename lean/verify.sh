#!/usr/bin/env bash
# Run after installing the pinned Lean toolchain and Mathlib dependencies.
# Supply DD_MATHLIB_PATH if the dependencies are built outside .lake/packages.
set -euo pipefail
cd "$(dirname "$0")"
usage() { echo "Usage: bash verify.sh [--replay|--fresh]" >&2; exit 2; }
[[ $# -le 1 ]] || usage
case "${1:-}" in
    ""|--replay|--fresh) ;;
    *) usage ;;
esac
if command -v shasum >/dev/null; then shasum -a 256 -c SHA256SUMS
else sha256sum -c SHA256SUMS; fi
# Resolve both executables before changing directories. Elan reads lean-toolchain here.
toolbin="$(lean --print-prefix)/bin"
version="$("$toolbin/lean" --version)"
echo "$version"
case "$version" in
  *"version 4.33.1,"*) ;;
  *) echo "Use the pinned Lean 4.33.1 executable" >&2; exit 1 ;;
esac
libs="${DD_MATHLIB_PATH:-}"
if [[ -z "$libs" ]]; then
    packages="${MATHLIB_PACKAGES_DIR:-$PWD/.lake/packages}"
    [[ -d "$packages/mathlib/.lake/build/lib/lean" ]] ||
        { echo "First install the specified mathlib dependencies, see README.md." >&2; exit 1; }
    for path in "$packages"/*/.lake/build/lib/lean; do
        [[ ! -d "$path" ]] || libs="$(cd "$path" && pwd)${libs:+:$libs}"
    done
fi
dest="$(mktemp -d "${TMPDIR:-/tmp}/dotdepth-proof.XXXXXXXX")"
dest="$(cd "$dest" && pwd)"
trap 'rm -rf -- "$dest"' EXIT
echo "Checking in a new directory $dest"
cp -R Definitions "$dest/Definitions"
cp DotDepth.lean TraceSingle.lean Endpoint.lean lean-toolchain "$dest/"
cd "$dest"
export LEAN_PATH="$dest:$libs"
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
for mod in Definitions/hex_59/hex_d0/Def_TCS500_A_Foundations \
           Definitions/hex_ec/hex_7f/Def_TCS500_A_Automata; do
    "$toolbin/lean" -j"$LEAN_NUM_THREADS" -o "$mod.olean" "$mod.lean"
done
"$toolbin/lean" -j"$LEAN_NUM_THREADS" -DwarningAsError=true -o DotDepth.olean DotDepth.lean
"$toolbin/lean" -j"$LEAN_NUM_THREADS" -DwarningAsError=true Endpoint.lean
"$toolbin/lean" -j"$LEAN_NUM_THREADS" -DwarningAsError=true TraceSingle.lean
case "${1:-}" in
    --fresh) "$toolbin/leanchecker" --fresh -v DotDepth ;;
    --replay) "$toolbin/leanchecker" -v DotDepth ;;
esac
echo "Verification succeeded."
