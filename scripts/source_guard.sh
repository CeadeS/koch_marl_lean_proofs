#!/usr/bin/env bash
# Cheap textual guard that runs before any Lean code is built. It is not the
# security boundary (the kernels and the axiom whitelist are), but it fails early
# and visibly on constructs that have no place in this repository.
set -euo pipefail
fail=0
# 1. No escape hatches in the proof development.
if grep -RnE '\b(sorry|admit|native_decide|unsafe|implemented_by|extern|axiom|csimp|run_cmd|run_elab|run_meta|elab|macro|syntax|initialize)\b|\b(debug|bootstrap)\.' \
     --include='*.lean' KochMarl KochMarl.lean; then
  echo "::error::forbidden construct in KochMarl/"; fail=1
fi
# 2. The statements file may contain `sorry` and nothing else from the list.
if grep -nE '\b(admit|native_decide|unsafe|implemented_by|extern|axiom|csimp|run_cmd|run_elab|run_meta|elab|macro|syntax|initialize)\b|\b(debug|bootstrap)\.' Challenge.lean; then
  echo "::error::forbidden construct in Challenge.lean"; fail=1
fi
# 3. The challenge imports the trusted definitions only.
if [ "$(grep -c '^import ' Challenge.lean)" != "1" ] || ! grep -qx 'import KochMarl.Defs' Challenge.lean; then
  echo "::error::Challenge.lean must import exactly KochMarl.Defs"; fail=1
fi
# 4. Only Lean sources, no lakefile.lean (configuration must be declarative).
if [ -e lakefile.lean ]; then echo "::error::lakefile.lean is not allowed"; fail=1; fi
exit $fail
