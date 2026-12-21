#!/usr/bin/env bash
# Build the Section 3 and Appendix C modules from source in a fresh directory.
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
    # The continuous occupation proof uses interval integration and Fubini.
    # Those modules need not be dependencies of the two base projects.
    # Collect imports in "$@" for Bash 3.2, which lacks mapfile.
    set --
    while IFS= read -r module; do
      set -- "$@" "$module"
    done < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean | sort -u)
    lake build Paper "$@"
    LEAN_PATH=$(lake env printenv LEAN_PATH)
    ;;
  *) echo "Usage: $0 [--compiled]" >&2; exit 2 ;;
esac
stage=$(mktemp -d "${TMPDIR:-/tmp}/thin-section-three.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$here"/*.lean "$stage/"
export LEAN_PATH="$stage:$LEAN_PATH"
for part in Basis Coeff Flat Power Scores Distance Rows Stop Expansion Letters Branch Support \
    Vector Cost Charge Saved Bank Scans Bounds Degree Prepared List SeedBase SeedScale \
    SeedGroups Seed Uniform Scale Polynomial Plan Read Compile Wire Tap Ports Network \
    Collect Encode Attempt Decode CompleteScan Tests Available Keys Panels Tile Width \
    Final Circuit HalfHalving GroupRule GroupLater SteerFlexDef SteerState \
    SteerFlexControl SteerBounds SteerFlex SteerStep SteerFinish SteerInduct SteerStart \
    SteerSuffix HalfTracks HalfCell HalfRun HalfLaunch HalfGroups HalfLocal HalfBudget \
    HalfSpace HalfChance SteerReady SteerPay Threshold Simplex PoissonCounts Volume Hit \
    PoissonMatch Exchange Block Ordered Arrivals Renewal Sampling Coupling Typical \
    Continuous PoissonOccupy PoissonFinal PoissonColumns ''; do
  name="SectionThree$part"
  echo "Checking $name"
  lean --root="$stage" -DautoImplicit=false -o "$stage/$name.olean" "$stage/$name.lean"
done
for file in "$stage"/*.lean; do
  if [[ ! -f "${file%.lean}.olean" ]]; then
    echo "Missing build step for ${file##*/}" >&2
    exit 1
  fi
done
