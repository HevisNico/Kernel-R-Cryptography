#!/usr/bin/env bash
# Compile a module of this folder against kernel-R's pinned Lean/Mathlib package.
# Usage: KERNEL_R=/path/to/kernel-R ./build.sh OrderGoldreich ; then ./build.sh GoldAudit
# Requires `lake build` (or `lake exe cache get`) to have run in $KERNEL_R/proof/lean, and `lean`/`lake` on PATH.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
repo=${KERNEL_R:-"$D/../../../kernel-R"}
B="$D/build"; mkdir -p "$B"
deps=$(cd "$repo/proof/lean" && lake env printenv LEAN_PATH)
export LEAN_PATH="$B:$repo/proof/lean/.lake/build/lib/lean:$deps"
cd "$D"
[ -f "$B/OrderNecessity.olean" ] || lean -o "$B/OrderNecessity.olean" OrderNecessity.lean
lean -DwarningAsError=true -o "$B/$1.olean" "$1.lean"
