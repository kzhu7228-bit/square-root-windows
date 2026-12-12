#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/build/lib/lean
lean --version
for module in Research Unit Complete Sharper; do
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$module.olean" "$module.lean"
done
