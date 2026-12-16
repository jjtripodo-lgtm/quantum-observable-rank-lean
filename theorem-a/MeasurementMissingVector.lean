import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The concrete missing-vector geometry

The common environment vector is found against the actual system–ancilla
coefficients, not an unspecified constraint map.  The missing hyperplane has
normal Ω = ∑_{j<r} |j⟩⊗|j⟩; its equal real Schmidt coefficients need not be
normalized in a zero equation.  Taking the inner product with Ω thus leaves
the vector and environment coefficients unconjugated.
-/

namespace QuantumPublicationMeasurement.MissingVector

open scoped BigOperators
abbrev SystemAux (d a : ℕ) := Fin d × Fin a → ℂ

/-- A single trusted-ancilla slice of Ω's contraction with x⊗e. -/
def slice {r d a : ℕ} (h : r ≤ d) (x : SystemAux d a)
    (e : Fin r → ℂ) (b : Fin a) : ℂ :=
  ∑ j : Fin r, x (Fin.castLE h j, b) * e j

/-- All vectors with their entire ancillary fiber in the missing hyperplane,
for the *same* e. This is a complex subspace of the system–ancilla space. -/
def allowed {r d a : ℕ} (h : r ≤ d) (e : Fin r → ℂ) :
    Submodule ℂ (SystemAux d a) where
  carrier := {x | ∀ b, slice h x e b = 0}
  zero_mem' := by intro b; simp [slice]
  add_mem' := by
    intro x y hx hy b
    simpa [slice, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) (hx b) (hy b)
  smul_mem' := by
    intro c x hx b
    simpa [slice, mul_assoc, Finset.mul_sum] using congrArg (c * ·) (hx b)

/-- The literal k·a homogeneous complex equations on e from k system–ancilla vectors. -/
def constraintMap {r d a k : ℕ} (h : r ≤ d) (x : Fin k → SystemAux d a) :
    (Fin r → ℂ) →ₗ[ℂ] (Fin k × Fin a → ℂ) where
  toFun e u := slice h (x u.1) e u.2
  map_add' := by intro e f; funext u; simp [slice, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c e; funext u
    simp [slice, Finset.mul_sum, mul_left_comm]

/-- Rank-nullity translated to a *single* allowed subspace containing the
whole span, not independently selected environment vectors at each input. -/
theorem common_environment_on_span {r d a k : ℕ} (h : r ≤ d)
    (hk : k * a < r) (x : Fin k → SystemAux d a) :
    ∃ e : Fin r → ℂ, e ≠ 0 ∧
      Submodule.span ℂ (Set.range x) ≤ allowed h e := by
  classical
  let L := constraintMap h x
  have hn : ¬ Function.Injective L := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    simp at hd
    omega
  have hw : ∃ e : Fin r → ℂ, e ≠ 0 ∧ L e = 0 := by
    by_contra! hw
    apply hn
    intro e f hef
    apply sub_eq_zero.mp
    by_contra hne
    exact hw (e-f) hne (by rw [map_sub, hef, sub_self])
  obtain ⟨e, he, hL⟩ := hw
  refine ⟨e, he, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨i, rfl⟩ b
  exact congrFun hL (i,b)

/-- A single nonzero e cannot work for the full system: test its j-th
computational basis vector. This is about the concrete missing hyperplane,
not a proof of the general equivalence between channels and noiseless codes. -/
theorem no_full_product_in_hyperplane {r d : ℕ} (h : r ≤ d) (e : Fin r → ℂ) :
    (∀ x : Fin d → ℂ, (∑ j : Fin r, x (Fin.castLE h j) * e j) = 0) ↔ e = 0 := by
  classical
  constructor
  · intro hx
    funext i
    have htest := hx (fun u => if u = Fin.castLE h i then 1 else 0)
    simpa [ite_mul] using htest
  · rintro rfl x
    simp

/-- The physical separation behind the pair lower bound, including exact
d=2a+1 and larger ambient systems, arbitrary complex vectors and a trusted
ancilla of dimension a. No Jordan compression or oracle theorem is assumed. -/
theorem pair_missing_vector_geometry {d a : ℕ} (h : 2*a < d) :
    let r := 2*a+1
    let hr : r ≤ d := h
    (∀ X : Fin 2 → SystemAux d a, ∃ e : Fin r → ℂ, e ≠ 0 ∧
      Submodule.span ℂ (Set.range X) ≤ allowed hr e) ∧
    ¬ (∃ e : Fin r → ℂ, e ≠ 0 ∧ ∀ x : Fin d → ℂ,
      (∑ j : Fin r, x (Fin.castLE hr j) * e j) = 0) := by
  dsimp
  constructor
  · intro X
    exact common_environment_on_span h (Nat.lt_succ_self _) X
  · rintro ⟨e, he, hx⟩
    exact he ((no_full_product_in_hyperplane h e).mp hx)

#print axioms common_environment_on_span
#print axioms no_full_product_in_hyperplane
#print axioms pair_missing_vector_geometry
end QuantumPublicationMeasurement.MissingVector
