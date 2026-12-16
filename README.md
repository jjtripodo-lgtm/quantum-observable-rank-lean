# The rank problem for extreme complex quantum observables and flagged instruments

Public Lean verification artifact for John Tripodo's [Hexagon manuscript 2612.01360v1](https://hexagonmath.org/2612.01360v1). Research and formalization were substantially AI-assisted under the author's direction. No human peer review or worldwide priority claim is made.

## Main theorems
- `RankClosure.extreme_povm_rank_profile_iff` (RankClosureClassification.lean): exact numerical iff for finite-dimensional extreme complex POVMs.
- `RankClosure.extreme_instrument_minimal_kraus_rank_profile_iff` (RankClosureInstrument.lean): exact numerical iff for operational complex-linear completely positive, jointly trace-normalized flagged instruments, with actual minimal Kraus ranks.
- `RankClosure.Grid.ae_raw_extreme_instrument_after_common_normalization` (RankClosureAlmostEvery.lean): almost-everywhere common normalization for raw Kraus arrays.

The remaining sources supply quantitative raw and rational witnesses and random success probability. Not every manuscript constant or runtime claim is formalized.

## Rebuild

A fresh GNU/Linux source replay of the 46 published Lean files passed with Lean 4.31.0-rc1 and pinned Mathlib. All three statements above replayed. The [axiom report](AXIOM_REPORT.md) lists the 152 explicit queries; none used any axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

With elan, Git, Python 3 and the standard GNU command-line tools installed, use a fresh checkout with a writable parent directory:

```sh
lake exe cache get
sha256sum -c SHA256SUMS
lake env python3 replay_dag.py
```

The dependency manifest records the pinned revisions. The verified route is the direct Lean source replay in the Lake dependency environment, using `--trust=0 -DwarningAsError=true`, not the default `lake build` target. The parallel driver writes temporary replay outputs in a sibling `dag` directory; use a unique parent for a clean replay. The repository also includes the original serial `replay_rank_closure.sh`.

The Lean code is available under [Apache-2.0](LICENSE). The preprint's licence is separate. This is a source verification artifact, not a claim of external peer review, independent registry acceptance, or full formalization of the manuscript.

## Companion artifact: Theorem A
The proof for the separate [noiseless-code arity paper](https://hexagonmath.org/2612.01361v1) is in [`theorem-a/`](theorem-a/), with its own dependency manifest, replay instructions and axiom report.
