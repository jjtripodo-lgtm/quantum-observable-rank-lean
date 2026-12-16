#!/usr/bin/env bash
# Usage: bash replay_rank_closure.sh /path/to/pinned/Lake/project
# Requires existing local Lean and Mathlib artifacts; no network, no CI, no source changes.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
project="$(cd "${1:?supply the pinned Lean/Mathlib project root}" && pwd)"
scratch="$(mktemp -d)"
trap 'rm -r -- "$scratch"' EXIT
cd "$project"
want=0ed37c9258f123a2c76a2175596f75c2bd50f941
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$want"
lake env lean --version | grep -F '4.31.0-rc1'
# Some partial caches lack these three exact pinned Mathlib objects. Build only
# what is missing, privately, under a fresh overlay; leave the existing cache intact.
ml="$project/.lake/packages/mathlib"
for needed in Algebra/Order/Ring/Finset Data/Fin/Tuple/Finset Algebra/MvPolynomial/SchwartzZippel; do
  if ! test -f "$ml/.lake/build/lib/lean/Mathlib/$needed.olean"; then
    if ! test -d "$scratch/overlay/Mathlib"; then
      mkdir -p "$scratch/overlay"
      cp -as "$ml/.lake/build/lib/lean/Mathlib" "$scratch/overlay/Mathlib"
    fi
    mkdir -p "$scratch/overlay/Mathlib/$(dirname "$needed")"
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean --trust=0 --root="$2" -o "$1/Mathlib/$3.olean" "$2/Mathlib/$3.lean"' _ "$scratch/overlay" "$ml" "$needed"
  fi
done
for m in RankClosureArithmetic RankClosurePhysical RankClosureCounting RankClosureIncidence RankClosureBlockIncidence RankClosureSplitExistence RankClosureUnivariate RankClosureCoordinate RankClosureRealization RankClosureMinimalGram RankClosurePerturbation RankClosureClassification RankClosureFlagIncidence RankClosureFlagCoordinates RankClosureFlagRaw RankClosureFlagChoi RankClosureFlagPerturbation RankClosureFlagMixed RankClosureFlagClassification RankClosureChoiMap RankClosureKraus RankClosureInstrument RankClosureGrid RankClosureGridLines RankClosureBounded RankClosureCayley RankClosureCayleyChart RankClosureHermitianGrid RankClosureCramer RankClosureGaussianQ RankClosureCayleySynthesis RankClosureCayleyBound RankClosureHeight RankClosureCayleyHeight RankClosureRational RankClosureHeightRuntime RankClosureRationalHeight RankClosureRationalInstrument RankClosureCertificate RankClosureRandomPolynomial RankClosureRandomTest RankClosureRandomTrial RankClosureRandomCertificate RankClosureAlmostEvery RankClosureRawProbability RankClosureRealChart; do
  cp "$src/$m.lean" "$scratch/$m.lean"
  sha256sum "$scratch/$m.lean"
  lake env bash -c 'export LEAN_PATH="$1:$1/overlay:$LEAN_PATH"; exec lean --trust=0 -DwarningAsError=true --root="$1" -o "$1/$2.olean" "$1/$2.lean"' _ "$scratch" "$m" | tee "$scratch/$m.audit"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool|admit|^.*error:' "$scratch/$m.audit"; then
    echo "Nonstandard declaration or error" >&2; exit 1
  fi
done
