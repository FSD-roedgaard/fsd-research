#!/bin/sh
set -eu
cd "$(dirname "$0")"
engine="${LEAN:-lean}"
: "${MATHLIB_DIR:?Set MATHLIB_DIR to the root of a built mathlib 4.19.0 checkout}"
test -f "$MATHLIB_DIR/.lake/build/lib/lean/Mathlib/Algebra/Field/Basic.olean"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
LEAN_PATH="$work:$MATHLIB_DIR/.lake/build/lib/lean"
for d in "$MATHLIB_DIR"/.lake/packages/*/.lake/build/lib/lean; do
 if test -d "$d"; then LEAN_PATH="$LEAN_PATH:$d"; fi
done
export LEAN_PATH
"$engine" --version
for f in Entropy Law Cover Kernel Arithmetic; do
 echo "Checking $f.lean"
 "$engine" -o "$work/$f.olean" "$f.lean"
done
echo 'PASS H05 abstract finite covering lemmas and integer comparisons'
