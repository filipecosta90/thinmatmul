#!/usr/bin/env bash
# Replay both local Lean projects in fresh directories.
set -euo pipefail
project=$(cd "$(dirname "$0")" && pwd)
if [[ -x "$project/lean/.elan/bin/lake" ]]; then
    export ELAN_HOME="$project/lean/.elan"
    export PATH="$ELAN_HOME/bin:$PATH"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
stage=$(mktemp -d "${TMPDIR:-/tmp}/thin-matmul-lean.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
# Use the same audit snapshot even if the workspace changes during a replay.
mkdir -p "$stage/audit"
cp "$project/audit/"{Core,Real}.lean "$stage/audit/"
if [[ -n "${1:-}" ]]; then
    cp "$1" "$stage/audit/Manuscript.lean"
fi
for target in lean lean-real; do
    mkdir -p "$stage/$target"
    cp "$project/$target/"{*.lean,lean-toolchain,lake-manifest.json} "$stage/$target/"
done
cp -R "$project/lean/ThinMatmul" "$stage/lean/"
cd "$stage/lean"
lake build
lake env lean "$stage/audit/Core.lean"
cd "$stage/lean-real"
# Only external packages may be reused. No local .olean files are copied.
if [[ -d "$project/lean-real/.lake/packages/mathlib" ]]; then
    mkdir -p .lake
    ln -s "$project/lean-real/.lake/packages" .lake/packages
fi
# Collect imports in "$@" for Bash 3.2, which lacks mapfile.
set --
while IFS= read -r module; do
    set -- "$@" "$module"
done < <(awk '/^import Mathlib\./ {print $2}' ./*.lean | sort -u)
for dep in "$@"; do
    if [[ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/${dep//.//}.olean" ]]; then
        if [[ "${THIN_LOCAL_ONLY:-0}" == 1 ]]; then
            echo "Local Mathlib cache missing for $dep" >&2
            exit 1
        fi
        lake exe cache get "$@"
        break
    fi
done
lake build
lake env lean "$stage/audit/Real.lean"
if [[ -f "$stage/audit/Manuscript.lean" ]]; then
    lake env lean "$stage/audit/Manuscript.lean"
fi
