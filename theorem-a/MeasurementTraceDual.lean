import MeasurementChannelTransport
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.RCLike.Extend
/-! Exact Hermitian-matrix representation and self-duality of finite matrix prices. -/
open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.TraceDual
variable {U : Type*} [Fintype U] [DecidableEq U]

noncomputable def pairing (B A : Sq U) : ℝ := (B*A).trace.re

theorem hermitian_price (f : Sq U →ₗ[ℝ] ℝ) :
    ∃ H : Sq U, H.IsHermitian ∧ ∀ A : Sq U, A.IsHermitian → f A = pairing H A := by
  let g : Sq U →ₗ[ℂ] ℂ := Module.Dual.extendRCLike f
  let C : Sq U := fun i j => g (Matrix.single j i 1)
  have hg (A : Sq U) : g A = (C*A).trace := by
    induction A using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B hA hB => simp [map_add,hA,hB,Matrix.mul_add]
    | h_std_basis i j z =>
      have hs : (Matrix.single i j z : Sq U) = z • Matrix.single i j (1:ℂ) := by simp
      rw [trace_mul_single, hs, map_smul]
      change z * _ = _ * z
      exact mul_comm _ _
  let H := (2:ℝ)⁻¹ • (C+Cᴴ)
  have hH : H.IsHermitian := by
    change ((2:ℝ)⁻¹ • (C+Cᴴ))ᴴ = _
    simp [H, add_comm]
  refine ⟨H,hH,?_⟩
  intro A hA
  have hform : f A = (C*A).trace.re := by
    rw [←hg]
    exact (Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) f A).symm
  have hstar : (Cᴴ*A).trace = star (C*A).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hA.eq,trace_mul_comm]
  simp [H,pairing,Matrix.add_mul,Matrix.trace_add,hstar,hform]
  ring

omit [DecidableEq U] in
/-- Trace prices nonnegative on every PSD test are themselves PSD. -/
theorem psd_of_pairing {H : Sq U} (hh : H.IsHermitian)
    (h : ∀ Q : Sq U, Q.PosSemidef → 0 ≤ pairing H Q) : H.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hh,fun x => ?_⟩
  have ht := h (vecMulVec x (star x)) (posSemidef_vecMulVec_self_star x)
  rw [pairing,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at ht
  have he := star_dotProduct x (H *ᵥ x)
  rw [star_mulVec,hh.eq,← dotProduct_mulVec] at he
  have hi := congrArg Complex.im he
  simp at hi
  exact Complex.nonneg_iff.mpr ⟨ht,by linarith⟩
#print axioms hermitian_price
#print axioms psd_of_pairing
end QuantumPublicationTargets.TraceDual
