#!/bin/sh
set -eu
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
while IFS= read -r module; do
    lake env sh -c 'export LEAN_PATH="$1:${LEAN_PATH:-}"; lean -o "$1/$2.olean" "$2.lean"' sh "$out" "$module"
done < targets.txt
