# Extreme complex quantum observables and flagged instruments

John Tripodo · [Manuscript](https://hexagonmath.org/2612.01360v1)

This branch contains the full proof dependencies of the two numerical equivalences. See formalization.yaml for the informal statements and AI disclosures. Challenge.lean defines the physical objects from Mathlib alone. Its two intentional proof holes are filled in Solution.lean using the RankClosure modules. Zero ranks allow inactive outcomes. The comparison omits quantitative and genericity claims.

Use Lean 4.35.0, then run `lake exe cache get` and `lake build Challenge Solution`. The earlier [source release](https://github.com/jjtripodo-lgtm/quantum-observable-rank-lean/tree/4f6f8999eb1eb7d06b6fedb491ed10b0d888d6e8) also includes additional results. This port is for verification. No registry approval is implied.
