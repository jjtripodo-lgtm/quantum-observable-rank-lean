import MeasurementTwoColumnSeparation
import MeasurementPairNormalization
/-! A normalized finite CHSH witness is an actual positive-parent sign test. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.Bell
open TraceDual TwoColumn PairReduction Transport
variable {U : Type*} [Fintype U]

noncomputable def price (H : Sq U) : Sq U →+ ℝ where
  toFun := pairing H
  map_zero' := by simp [pairing]
  map_add' _ _ := by simp [pairing, Matrix.mul_add]

theorem trace_product_nonneg {P Q : Sq U} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    0 ≤ pairing P Q := by
  classical
  let V := CFC.sqrt P
  have hh : V.IsHermitian := (CFC.sqrt_nonneg P).posSemidef.isHermitian
  have hs : V*V=P := by simpa only [sq] using CFC.sq_sqrt P hp.nonneg
  have h := (Complex.nonneg_iff.mp ((hq.conjTranspose_mul_mul_same V).trace_nonneg)).1
  rw [hh.eq,trace_mul_cycle,hs] at h
  exact h

theorem symmetry_bounds [DecidableEq U] (S : Sq U) (h : S.IsHermitian) (h2 : S*S=1) :
    (1+S).PosSemidef ∧ (1-S).PosSemidef := by
  constructor
  · have hp := (posSemidef_conjTranspose_mul_self (1+S)).smul (show 0 ≤ (2:ℝ)⁻¹ by norm_num)
    have he : (2:ℝ)⁻¹ • ((1+S)ᴴ*(1+S)) = 1+S := by
      simp only [conjTranspose_add,conjTranspose_one,h.eq,Matrix.add_mul,Matrix.mul_add,h2,Matrix.one_mul,Matrix.mul_one]
      module
    rwa [he] at hp
  · have hp := (posSemidef_conjTranspose_mul_self (1-S)).smul (show 0 ≤ (2:ℝ)⁻¹ by norm_num)
    have he : (2:ℝ)⁻¹ • ((1-S)ᴴ*(1-S)) = 1-S := by
      simp only [conjTranspose_sub,conjTranspose_one,h.eq,Matrix.sub_mul,Matrix.mul_sub,h2,Matrix.one_mul,Matrix.mul_one]
      module
    rwa [he] at hp

noncomputable def bellTest {m : ℕ} (S T : Sq (Fin m))
    (sp : (1+S).PosSemidef) (sm : (1-S).PosSemidef)
    (tp : (1+T).PosSemidef) (tm : (1-T).PosSemidef) : SignTest m 2 where
  c := 2 • price 1
  l := ![price (S+T), price (S-T)]
  pos s Q hQ := by
    have hq := (ConeSeparation.positive_iff_psd Q).mp hQ
    have hpp := trace_product_nonneg sp hq
    have hpm := trace_product_nonneg sm hq
    have htp := trace_product_nonneg tp hq
    have htm := trace_product_nonneg tm hq
    simp only [pairing,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,trace_add,trace_sub,
      Complex.add_re,Complex.sub_re] at hpp hpm htp htm
    cases h : s 0 <;> cases g : s 1 <;>
      simp [Fin.sum_univ_two,h,g,price,pairing,Matrix.add_mul,Matrix.sub_mul] <;> linarith

/-- The expectation score is literally the sign-test score of the same W. -/
theorem score_bell {m : ℕ} (A : Fin 2 → Sq U) (W : Matrix U (Fin m) ℂ)
    (S T : Sq (Fin m)) (sp sm tp tm) :
    score (bellTest S T sp sm tp tm) W A =
    2*(Wᴴ*W).trace.re + pairing S (Wᴴ*(A 0+A 1)*W) + pairing T (Wᴴ*(A 0-A 1)*W) := by
  simp [score,bellTest,Fin.sum_univ_two,price,pairing,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_sub]
  ring

theorem factor_negative [DecidableEq U] {m k : ℕ} (T : SignTest m k)
    (W : Matrix U (Fin m) ℂ) (A : Fin k → Sq U) (h : score T W A < 0) :
    ∃ j : ℕ, ∃ X : Matrix U (Fin j) ℂ, j ≤ m ∧ Xᴴ*X=1 ∧ ¬compatible (fun i => Xᴴ*A i*X) := by
  obtain ⟨j,X,C,hj,hX,rfl⟩ := range_factor W
  refine ⟨j,X,hj,hX,fun hc => ?_⟩
  have hp := score_nonnegative T C hc
  have he : (X*C)ᴴ*(X*C) = Cᴴ*C := by
    calc
      _ = Cᴴ*(Xᴴ*X)*C := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hX,Matrix.mul_one]
  unfold score at h hp
  rw [he] at h
  simp only [conjTranspose_mul,Matrix.mul_assoc] at h hp
  exact (not_lt_of_ge hp) h
#print axioms symmetry_bounds
#print axioms score_bell
#print axioms factor_negative
end QuantumPublicationTargets.Bell
