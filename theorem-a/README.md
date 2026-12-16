# Theorem A: Optimal arity of exact compatibility-threshold tests

Lean companion to John Tripodo, [*Optimal arity of exact compatibility-threshold tests for noiseless quantum codes*](https://hexagonmath.org/2612.01361v1). This directory is separate from the rank-classification artifact.

The entry point is [`MeasurementOperationalTheorem.lean`](MeasurementOperationalTheorem.lean), declaration `QuantumPublicationTargets.OperationalTheorem.exact_physical_arity_and_states`. For positive code dimension `d` and trusted ancillary dimension `a`, the least bank arity is 0 if `d = 1`, 2 if `1 < d ≤ 2a`, and 3 otherwise. The statement uses trace-one positive semidefinite states and equality of exact compatibility-window endpoints. This is not a sample-complexity or finite-shot estimation result. The proof uses alternative upper-bound constructions, rather than a line-by-line formalization of the manuscript.

## Replay

From this directory, using the pinned toolchain in `lean-toolchain` and with the dependencies in `lake-manifest.json` available:

```sh
lake exe cache get
sha256sum -c SHA256SUMS
lake env python3 replay.py
```

The theorem file prints its axiom dependencies. Mathlib is a pinned external dependency and is not vendored here.

The direct replay builds fresh local theorem objects without modifying the dependency cache. See the [fresh axiom report](AXIOM_REPORT.md). This is not a claim that a default `lake build` was used.

## License

The Lean sources and replay script are provided under [Apache-2.0](../LICENSE). This does not change the manuscript's license. Mathlib remains a separate dependency under its own license.
