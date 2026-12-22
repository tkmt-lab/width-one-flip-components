#!/usr/bin/env bash
# Run from any working directory with the lean binary on PATH.
set -euo pipefail
cd "$(dirname "$0")"

build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir"
lean --version
for module in Board Encoding Chains Connectivity Classification Extremal Blocks Results; do
  echo "checking $module.lean"
  lean -j1 -M2048 -DwarningAsError=true -o "$build_dir/$module.olean" "$module.lean"
done
