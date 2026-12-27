#!/usr/bin/env bash
# Use the Longfellow mathlib environment, but recompile the sole local
# dependency and all opening modules into a new temporary directory.
set -euo pipefail
cd "$(dirname "$0")"
formal="$(cd "${LONGFELLOW_FORMAL:-../../../../longfellow-zk/formal}" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/SumcheckV1" "$build/HinokiOpening"
paths="$(cd "$formal" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$build:$paths"
lean --version
lean -R "$formal/sumcheck-v1" -o "$build/SumcheckV1/Counting.olean" \
    "$formal/sumcheck-v1/SumcheckV1/Counting.lean"
for module in Probability Algebra Folds Batch Opening Sampling Protocol Tensor \
    Explanation Reduction Estimates Profiles Packing Completeness Rows
do
    printf 'Checking %s\n' "$module"
    lean -DwarningAsError=true -o "$build/HinokiOpening/$module.olean" \
        "HinokiOpening/$module.lean"
done
lean -DwarningAsError=true Audit.lean
