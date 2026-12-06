#!/usr/bin/env bash
set -e
export PATH=/tmp/claude-0/s/789434347176/scratchpad/lean/bin:$PATH
repo=/home/user/kernel-R; D=/tmp/claude-0/s/789434347176/scratchpad/goldlean; B=$D/build; mkdir -p $B
deps=$(cd $repo/proof/lean && lake env printenv LEAN_PATH)
export LEAN_PATH="$B:$repo/proof/lean/.lake/build/lib/lean:$deps"
cd $D
[ -f $B/OrderNecessity.olean ] || lean -o $B/OrderNecessity.olean OrderNecessity.lean
lean -DwarningAsError=true -o $B/$1.olean $1.lean
