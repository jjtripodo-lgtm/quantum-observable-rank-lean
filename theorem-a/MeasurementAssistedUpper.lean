import MeasurementSchmidtFrame
import MeasurementPauliBank
/-! Complete exact sufficient-ancilla upper bound. No finite-precision or
balanced quantitative robustness assertion is made. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology
open Matrix Set Filter
namespace QuantumPublicationTargets.AssistedUpper
open PauliBank CodeExtraction LogicalQubit TraceDual PhysicalSquares CHSHLimit Transport

theorem pullback_smul {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
    (K : E→Matrix V U ℂ) (r : ℝ) (M : Sq V) :
    pullback K (r • M) = r • pullback K M := by
  simp only [pullback_matrix,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem binary_pull {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq U] [DecidableEq V] (K : E→Matrix V U ℂ) (hu : unitalKraus K)
    {M : Sq V} (h : binary M) : binary (pullback K M) := by
  have hh : pullHom K 1 = 1 := hu
  constructor
  · change positive (1 + pullHom K M)
    rw [← hh,← map_add]
    exact positive_pullback K h.1
  · change positive (1 - pullHom K M)
    rw [← hh,← map_sub]
    exact positive_pullback K h.2

theorem bank_characterizes {U V E A : Type*} [Fintype U] [Fintype V] [Fintype E] [Fintype A]
    [DecidableEq U] [DecidableEq V] [DecidableEq A]
    (X : Matrix (V×A) (Fin 2) ℂ) (hx : Xᴴ*X=1) (hfull : fullSchmidt X)
    (K : E→Matrix V U ℂ) (hu : unitalKraus K) :
    radialPreserved K (bank X) ↔ fullCode K := by
  refine ⟨fun hr => ?_, fun hc => fullCode_radialPreserved K hu hc (bank X)⟩
  classical
  let J := ancillaKraus (A:=A) K
  have hj : unitalKraus J := unital_ancilla K hu
  let r (n : ℕ) : ℝ := w + (1-w)*(1/((n:ℝ)+1))
  have hR (n : ℕ) : w < r n ∧ r n ≤ 1 := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    have h' : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ hn).mpr (by simp)
    have hw' := sub_pos.mpr w_lt_one
    constructor
    · exact lt_add_of_pos_right _ (mul_pos hw' (one_div_pos.mpr hn))
    · dsimp [r]
      linarith [mul_le_mul_of_nonneg_left h' hw'.le]
  have rlim : Tendsto r atTop (𝓝 w) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (1-w)
    simpa [r] using h.const_add w
  let G (i : Fin 2) := pullback J (bank X i)
  let B (n : ℕ) (i : Fin 2) := r n • G i
  have he (n : ℕ) (i : Fin 2) : pullback J (radial (bank X) (r n) i) = B n i := by
    change pullback J (r n • bank X i)=_
    exact pullback_smul J (r n) _
  have bin (n : ℕ) (i : Fin 2) : binary (radial (bank X) (r n) i) :=
    binary_scaled _ (bank_binary X hx i) (w_pos.le.trans (hR n).1.le) (hR n).2
  have bB (n : ℕ) (i : Fin 2) : binary (B n i) :=
    he n i ▸ binary_pull J hj (bin n i)
  have bad (n : ℕ) : ¬compatible (B n) := by
    intro hc
    apply bank_incompatible X hx (hR n).1
    apply (hr (r n) (w_pos.le.trans (hR n).1.le) (bin n)).mpr
    change compatible (fun i => pullback J (radial (bank X) (r n) i))
    simpa only [he] using hc
  have hlim : Tendsto B atTop (𝓝 (fun i => w • G i)) := by
    exact tendsto_pi_nhds.mpr (fun i => rlim.smul_const (G i))
  obtain ⟨W,S,T,hW,hWH,hS,hSS,hT,hTT,hval⟩ := limiting_symmetries bB bad hlim
  apply joint_score_implies_fullCode K hu X hx hfull W S T hW hS hSS hT hTT w w_sq
  simp only [hs,hWH.eq,pairing,Matrix.add_mul,Matrix.sub_mul,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  change 2*(W*W).trace.re + w*((S*(W*G 0*W)).trace.re + (T*(W*G 0*W)).trace.re +
    ((S*(W*G 1*W)).trace.re - (T*(W*G 1*W)).trace.re)) ≤ 0
  simp only [pairing,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,trace_add,trace_sub,trace_smul,Complex.add_re,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hval
  linarith

/-- Literal existential bank of two physical binary observables for every
output dimension d≥2 with a trusted ancilla of size at least ceil(d/2).
No rank, Kraus number, input dimension, or real-field restriction. -/
theorem assisted_pair_upper (d a : ℕ) (hd : 2≤d) (ha : d≤2*a) : bankExists d a 2 := by
  obtain ⟨X,hx,hf⟩ := SchmidtFrame.explicit_frame d a hd ha
  exact ⟨bank X,bank_binary X hx,fun _ _ K _ _ hu => bank_characterizes X hx hf K hu⟩

#print axioms bank_characterizes
#print axioms assisted_pair_upper
end QuantumPublicationTargets.AssistedUpper
