import MeasurementPhysicalSquares
/-! Exact endpoint: one common nonzero Kraus witness simultaneously
intertwines both logical observables on every environment slice. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.KrausRigidity
open TraceDual PhysicalSquares Transport
variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]

theorem sliced_pullback (K : E→Matrix V U ℂ) (W : Sq U) (A : Sq V) :
    ∑ e, (K e*W)ᴴ*A*(K e*W) = Wᴴ*pullback K A*W := by
  rw [pullback_matrix,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp only [conjTranspose_mul,Matrix.mul_assoc]

theorem sliced_pairing (K : E→Matrix V U ℂ) (W : Sq U) (A : Sq V) (S : Sq U) :
    ∑ e, pairing S ((K e*W)ᴴ*A*(K e*W)) = pairing S (Wᴴ*pullback K A*W) := by
  unfold pairing
  rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,sliced_pullback]

theorem total_hs [DecidableEq U] [DecidableEq V] (K : E→Matrix V U ℂ) (hu : unitalKraus K) (W : Sq U) :
    ∑ e, hs (K e*W) = hs W := by
  have h := sliced_pullback K W 1
  change pullback K 1=1 at hu
  simp only [Matrix.mul_one,hu] at h
  unfold hs
  rw [← Complex.re_sum,← trace_sum,h]

/-- Exact nonpositive Tsirelson score forces zero defect in every physical
slice, with the same U,V prices and the same matrix witness throughout. -/
theorem endpoint_slices [DecidableEq U] [DecidableEq V] (K : E→Matrix V U ℂ)
    (hu : unitalKraus K) (W : Sq U) {P L M : Sq V} (hp : P.IsHermitian) (hp2 : P*P=P)
    (hl : L.IsHermitian) (hl2 : L*L=P) (hm : M.IsHermitian) (hm2 : M*M=P)
    {S T : Sq U} (hS : S.IsHermitian) (hs2 : S*S=1) (hT : T.IsHermitian) (ht2 : T*T=1)
    (w : ℝ) (hw : w^2=1/2)
    (hscore : 2*hs W+w*(pairing (S+T) (Wᴴ*pullback K L*W) +
        pairing (S-T) (Wᴴ*pullback K M*W)) ≤ 0) :
    ∀ e, let R := K e*W
         P*R=R ∧ L*R=R*((-w) • (S+T)) ∧ M*R=R*((-w) • (S-T)) := by
  let R e := K e*W
  let Z e := L*R e + w • (R e*(S+T))
  let Y e := M*R e + w • (R e*(S-T))
  let C e := (1-P)*R e
  have hsum : ∑ e, (hs (Z e)+hs (Y e)+2*hs (C e)) ≤ 0 := by
    simp_rw [show ∀ e, hs (Z e)+hs (Y e)+2*hs (C e) =
      4*hs (R e)+2*w*(pairing (S+T) ((R e)ᴴ*L*R e) + pairing (S-T) ((R e)ᴴ*M*R e))
      from fun e => slice_squares (R e) hp hp2 hl hl2 hm hm2 hS hs2 hT ht2 w hw]
    dsimp only [R]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_add_distrib,sliced_pairing,sliced_pairing,total_hs K hu W]
    linarith
  intro e
  have hnn (i : E) : 0 ≤ hs (Z i)+hs (Y i)+2*hs (C i) := by
    linarith [hs_nonnegative (Z i),hs_nonnegative (Y i),hs_nonnegative (C i)]
  have hone := (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ e)).trans hsum
  have hz := (hs_zero (Z e)).mp (by linarith [hs_nonnegative (Z e),hs_nonnegative (Y e),hs_nonnegative (C e)])
  have hy := (hs_zero (Y e)).mp (by linarith [hs_nonnegative (Z e),hs_nonnegative (Y e),hs_nonnegative (C e)])
  have hc := (hs_zero (C e)).mp (by linarith [hs_nonnegative (Z e),hs_nonnegative (Y e),hs_nonnegative (C e)])
  change P*R e = R e ∧ L*R e = R e*((-w) • (S+T)) ∧ M*R e = R e*((-w) • (S-T))
  dsimp only [Z,Y,C] at hz hy hc
  rw [Matrix.sub_mul,Matrix.one_mul] at hc
  refine ⟨(sub_eq_zero.mp hc).symm,?_,?_⟩
  · simpa only [neg_smul,Matrix.mul_neg,Matrix.mul_smul] using eq_neg_of_add_eq_zero_left hz
  · simpa only [neg_smul,Matrix.mul_neg,Matrix.mul_smul] using eq_neg_of_add_eq_zero_left hy

#print axioms sliced_pullback
#print axioms endpoint_slices
end QuantumPublicationTargets.KrausRigidity
