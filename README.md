# The rank problem for extreme complex quantum observables and flagged instruments

Source release candidate for John Tripodo's [Hexagon manuscript 2612.01360v1](https://hexagonmath.org/2612.01360v1). Research and formalization were substantially AI-assisted under the author's direction. No human peer review or worldwide priority claim is made.

## Main theorems
- `RankClosure.extreme_povm_rank_profile_iff` (RankClosureClassification.lean): exact numerical iff for finite-dimensional extreme complex POVMs.
- `RankClosure.extreme_instrument_minimal_kraus_rank_profile_iff` (RankClosureInstrument.lean): exact numerical iff for operational complex-linear completely positive, jointly trace-normalized flagged instruments, with actual minimal Kraus ranks.
- `RankClosure.Grid.ae_raw_extreme_instrument_after_common_normalization` (RankClosureAlmostEvery.lean): almost-everywhere common normalization for raw Kraus arrays.

The remaining sources supply quantitative raw and rational witnesses and random success probability. Not every manuscript constant or runtime claim is formalized. The original local records describe strict trust-zero replays with only the three standard Lean axioms for principal endpoints; new public-package compilation, independent external reproduction and registry acceptance are not yet established.

## Rebuild
The toolchain and Mathlib revision pin the previously checked development. With elan and git installed:
```sh
lake update
lake exe cache get
bash replay_rank_closure.sh .
```
The replay iterates the original source closure in a fresh temporary directory. SHA256SUMS authenticates the 46 original Lean files. The Lake configuration is newly prepared and has not yet been tested. An independent statement comparison package and Palomar submission must be checked before representing the release as registry-verified.

Only the scoped mathematical sources are included, no private repository history, unrelated research, or credentials.

## Registry status
Palomar currently requires module headers on every Lean source, an independent Mathlib-only Challenge, a matching Solution and Comparator configuration, a dependency manifest, metadata, and a licence. The published legacy-layout source snapshot is intentionally kept byte-identical to the already internally replayed sources. A module-system port and fresh compilation are prerequisites to the intended registry submission. Do not interpret the public upload as independent verification.
