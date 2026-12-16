import PhysicalStatements
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Exact joint-parent transport for the physical definitions in the manuscript handoff. -/
open scoped BigOperators Matrix
open Matrix
namespace QuantumPublicationTargets
namespace Transport
variable {I O E : Type*} [Fintype I] [Fintype O] [Fintype E]

/-- An equivalent finite-matrix quadratic characterization of literal
positivity. In particular the compression argument does not require
succeeding on independently chosen effects. -/
theorem positive_iff (A : Sq O) :
    positive A ↔ A.IsHermitian ∧ ∀ x : O → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  constructor
  · rintro ⟨hA, hx⟩
    refine ⟨Matrix.ext (fun i j => (hA i j).symm), fun x => ?_⟩
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hx x
  · rintro ⟨hA, hx⟩
    refine ⟨fun i j => (congrFun (congrFun hA i) j).symm, fun x => ?_⟩
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hx x

theorem positive_congruence {A : Sq O} (hA : positive A) (B : Matrix O I ℂ) :
    positive (Bᴴ * A * B) := by
  obtain ⟨hH, hP⟩ := (positive_iff A).mp hA
  refine (positive_iff _).mpr ⟨isHermitian_conjTranspose_mul_mul B hH, fun x => ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using hP (B *ᵥ x)

theorem positive_zero : positive (0 : Sq O) := by
  constructor <;> simp

theorem positive_add {A B : Sq O} (hA : positive A) (hB : positive B) :
    positive (A+B) := by
  constructor
  · intro i j
    simp [hA.1 i j, hB.1 i j]
  · intro x
    simpa [mul_add, add_mul, Finset.sum_add_distrib] using add_nonneg (hA.2 x) (hB.2 x)

theorem positive_finset {U : Type*} (s : Finset U) (F : U → Sq O)
    (h : ∀ u ∈ s, positive (F u)) : positive (∑ u ∈ s, F u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (positive_zero (O := O))
  | insert u s hu ih =>
    rw [Finset.sum_insert hu]
    exact positive_add (h u (Finset.mem_insert_self ..))
       (ih (fun v hv => h v (Finset.mem_insert_of_mem hv)))

omit [Fintype I] in
theorem pullback_matrix (K : E → Matrix O I ℂ) (A : Sq O) :
    pullback K A = ∑ e, (K e)ᴴ * A * (K e) := by
  classical
  ext x y
  simp only [pullback, sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun e _ => Finset.sum_comm)

theorem positive_pullback (K : E → Matrix O I ℂ) {A : Sq O} (hA : positive A) :
    positive (pullback K A) := by
  rw [pullback_matrix]
  exact positive_finset _ _ (fun e _ => positive_congruence hA (K e))

/-- Use one map on the entire parent; summation and subtraction commute. -/
def pullHom (K : E → Matrix O I ℂ) : Sq O →+ Sq I where
  toFun := pullback K
  map_zero' := by
    classical
    simp [pullback_matrix]
  map_add' := by
    intro A B
    classical
    simp [pullback_matrix, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem compatible_of_positive_unital {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {k : ℕ} (F : Sq U →+ Sq V)
    (hpos : ∀ P, positive P → positive (F P)) (hone : F 1 = 1)
    {A : Fin k → Sq U} (hA : compatible A) :
    compatible (fun i => F (A i)) := by
  classical
  obtain ⟨G,hG,h1,hm⟩ := hA
  refine ⟨fun s => F (G s), fun s => hpos _ (hG s), ?_, ?_⟩
  · rw [← map_sum, h1, hone]
  · intro i
    change (∑ s, if s i then F (G s) else -F (G s)) = F (A i)
    rw [← hm i, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s i <;> simp [hs]

theorem compatible_pullback [DecidableEq I] [DecidableEq O]
    (K : E → Matrix O I ℂ) (hu : unitalKraus K) {k : ℕ} {A : Fin k → Sq O}
    (hA : compatible A) : compatible (fun i => pullback K (A i)) :=
  compatible_of_positive_unital (pullHom K) (fun _ => positive_pullback K) hu hA

omit [Fintype O] [Fintype E] in
/-- Literal coordinate statement of a code in product/matrix form. -/
theorem fullCode_matrix [DecidableEq O] (K : E → Matrix O I ℂ) :
    fullCode K ↔ ∃ (J : Matrix I O ℂ) (c : E → ℂ), Jᴴ * J = 1 ∧
      ∀ e, K e * J = c e • (1 : Sq O) := by
  constructor
  · rintro ⟨J,c,hJ,hK⟩
    refine ⟨J,c,Matrix.ext ?_,fun e => Matrix.ext ?_⟩
    · intro x y
      simpa [Matrix.mul_apply, Matrix.one_apply] using hJ x y
    · intro x y
      by_cases h : x=y <;> simpa [Matrix.mul_apply, Matrix.one_apply, h] using hK e x y
  · rintro ⟨J,c,hJ,hK⟩
    refine ⟨J,c,fun x y => ?_,fun e x y => ?_⟩
    · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJ x) y
    · by_cases h : x=y <;>
        simpa [Matrix.mul_apply, Matrix.one_apply, h] using congrFun (congrFun (hK e) x) y

/-- A left code recovers every observable after the same unital Kraus map.
The denominator-free proof also covers empty finite index types. -/
theorem recovery_of_fullCode [DecidableEq I] [DecidableEq O]
    (K : E → Matrix O I ℂ) (hu : unitalKraus K) (hC : fullCode K) :
    ∃ J : Matrix I O ℂ, Jᴴ*J=1 ∧ ∀ A : Sq O, Jᴴ * (pullback K A) * J = A := by
  classical
  obtain ⟨J,c,hJ,hK⟩ := (fullCode_matrix K).mp hC
  refine ⟨J,hJ,?_⟩
  let m : ℂ := ∑ e, star (c e) * c e
  have hs (A : Sq O) : Jᴴ * (pullback K A) * J = m • A := by
    rw [pullback_matrix, Matrix.mul_sum, Matrix.sum_mul]
    change (∑ e : E, (Jᴴ * ((K e)ᴴ * A * K e)) * J) = m • A
    calc
      _ = ∑ e : E, (K e * J)ᴴ * A * (K e * J) := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = m • A := by
        simp [hK, smul_smul, m, Finset.sum_smul, mul_comm]
  have h1 := hs 1
  change pullback K 1 = 1 at hu
  rw [hu, Matrix.mul_one, hJ] at h1
  intro A
  rw [hs]
  calc
    m • A = (m • (1 : Sq O)) * A := by simp
    _ = A := by rw [← h1, Matrix.one_mul]

/-- Compression by J is positive and additive. -/
def compressHom (J : Matrix I O ℂ) : Sq I →+ Sq O where
  toFun A := Jᴴ * A * J
  map_zero' := by simp
  map_add' := by intro x y; simp [Matrix.mul_add, Matrix.add_mul]

theorem compatible_iff_of_fullCode [DecidableEq I] [DecidableEq O]
    (K : E → Matrix O I ℂ) (hu : unitalKraus K) (hC : fullCode K)
    {k : ℕ} (A : Fin k → Sq O) :
    compatible A ↔ compatible (fun i => pullback K (A i)) := by
  constructor
  · exact compatible_pullback K hu
  · intro hp
    obtain ⟨J,hJ,hh⟩ := recovery_of_fullCode K hu hC
    have hP := compatible_of_positive_unital (compressHom J)
      (fun P h => positive_congruence h J) (by change Jᴴ * (1 : Sq I) * J = 1; simpa only [Matrix.mul_one] using hJ) hp
    change compatible (fun i => Jᴴ * pullback K (A i) * J) at hP
    simpa only [hh] using hP

section Ancilla
variable {T : Type*} [Fintype T] [DecidableEq T]
open scoped Kronecker

omit [Fintype I] [Fintype O] [Fintype E] [Fintype T] in
/-- The manuscript's coordinate amplification is exactly the usual tensor by identity. -/
theorem ancilla_eq (K : E → Matrix O I ℂ) (e : E) :
    ancillaKraus (A := T) K e = K e ⊗ₖ (1 : Sq T) := by
  ext x y
  by_cases h : x.2 = y.2 <;> simp [ancillaKraus, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

def ampHom {U V : Type*} : Matrix U V ℂ →+ Matrix (U × T) (V × T) ℂ where
  toFun X := X ⊗ₖ (1 : Sq T)
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker A B _

omit [Fintype I] in
theorem unital_ancilla [DecidableEq I] [DecidableEq O]
    (K : E → Matrix O I ℂ) (h : unitalKraus K) :
    unitalKraus (ancillaKraus (A := T) K) := by
  classical
  change pullback K 1 = 1 at h
  rw [pullback_matrix] at h
  simp only [Matrix.mul_one] at h
  change pullback (ancillaKraus K) 1 = 1
  rw [pullback_matrix]
  simp only [ancilla_eq, Matrix.mul_one, conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← mul_kronecker_mul]
  calc
    _ = (ampHom (T := T)) (∑ e, (K e)ᴴ * K e) := (map_sum _ _ _).symm
    _ = 1 := by rw [h]; exact one_kronecker_one

omit [Fintype E] [Fintype O] in
theorem fullCode_ancilla [DecidableEq O] (K : E → Matrix O I ℂ) (h : fullCode K) :
    fullCode (ancillaKraus (A := T) K) := by
  obtain ⟨J,c,hJ,hK⟩ := (fullCode_matrix K).mp h
  apply (fullCode_matrix _).mpr
  refine ⟨J ⊗ₖ (1 : Sq T), c, ?_, ?_⟩
  · rw [conjTranspose_kronecker, Matrix.conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, hJ, one_kronecker_one]
  · intro e
    rw [ancilla_eq, ← mul_kronecker_mul, Matrix.one_mul, hK, smul_kronecker, one_kronecker_one]

/-- One noiseless code implies exact preservation of all binary-POVM
compatibility tests, including on entangled system–ancilla inputs. This is
one direction of the measurement manuscript, not the hard converse. -/
theorem fullCode_radialPreserved [DecidableEq I] [DecidableEq O]
    (K : E → Matrix O I ℂ) (hu : unitalKraus K) (hc : fullCode K)
    {k : ℕ} (B : Fin k → Sq (O × T)) : radialPreserved K B := by
  intro t _ _
  exact compatible_iff_of_fullCode _ (unital_ancilla K hu)
    (fullCode_ancilla K hc) (radial B t)

end Ancilla
#print axioms positive_congruence
#print axioms positive_pullback
#print axioms compatible_pullback
#print axioms fullCode_matrix
#print axioms recovery_of_fullCode
#print axioms compatible_iff_of_fullCode
#print axioms unital_ancilla
#print axioms fullCode_ancilla
#print axioms fullCode_radialPreserved
end Transport
end QuantumPublicationTargets
