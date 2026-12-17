#!/usr/bin/env bash
# Build the Section 3 modules from source in a fresh directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../lean-real"
if [[ -x ../lean/.elan/bin/lake ]]; then
  export ELAN_HOME="$(cd ../lean/.elan && pwd)"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
case "${1:-}" in
  --compiled) : "${LEAN_PATH:?Supply the compiled base projects and their dependencies}" ;;
  "")
    lake build Paper
    LEAN_PATH=$(lake env printenv LEAN_PATH)
    ;;
  *) echo "Usage: $0 [--compiled]" >&2; exit 2 ;;
esac
stage=$(mktemp -d "${TMPDIR:-/tmp}/thin-section-three.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$here"/*.lean "$stage/"
export LEAN_PATH="$stage:$LEAN_PATH"
for part in Seed Degree Uniform Basis Coeff Flat Power Prepared Letters Scores Saved \
    Distance Rows Stop Expansion Branch Support Bank Scans Vector Cost Wire \
    Charge Bounds Scale List Polynomial Plan Read Keys Panels Tile Width Final Threshold \
    Tap Ports Network Encode Attempt Decode Collect CompleteScan Available Compile Tests Circuit ''; do
  name="SectionThree$part"
  echo "Checking $name"
  lean --root="$stage" -DautoImplicit=false -o "$stage/$name.olean" "$stage/$name.lean"
done
