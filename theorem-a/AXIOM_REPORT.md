# Fresh strict Lean replay

All 46 source modules in this release and the `Solution` entry point were recompiled from these sources in a fresh local object directory, with `lean --trust=0 -DwarningAsError=true`. This receipt covers direct dependency-ordered Lean replay, not an independent Lake-managed source rebuild of Mathlib. It reused the pinned dependency artifacts.

- Lean 4.31.0-rc1, x86-64 Linux, commit `fd009949156901e6cf15b6d9bf1122294b8e697a`.
- Mathlib `0ed37c9258f123a2c76a2175596f75c2bd50f941`.
- Source identities: see `SHA256SUMS`; endpoint theorem module digest `1c9aaac7fbb06c86f4481afdc2823610d250d2b0ddc97d2daa94f341525b4d46`.

The theorem module reported:

```text
'QuantumPublicationTargets.OperationalTheorem.endpoint_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'QuantumPublicationTargets.OperationalTheorem.exact_physical_arity_and_states' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
