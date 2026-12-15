#!/usr/bin/env bash
# After lake build, run Lean's separate checker once for each local module.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
for file in GroemerDisks/*.lean; do
  module="GroemerDisks.$(basename "$file" .lean)"
  lake env leanchecker --verbose "$module"
done
# The root name is a prefix of each module. Replay only its own constants in
# the final step by selecting the root explicitly via Lean's replay library.
lake env lean ReplayRoot.lean
