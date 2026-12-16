import MeasurementBoundaryDual
import MeasurementKrausRigidity
/-! Exact dual mass and zero-slack multiplication, no singular inverse. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.SupportComplement
open BoundaryDual ConeSeparation TraceDual Bell MatrixSeparator PhysicalSquares Transport
variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E] {k:ℕ}

def signSum {N : Type*} [AddCommGroup N] (s : Fin k→Bool) (H : Fin k→N) : N :=
  ∑ i, signed (s i) (H i)

theorem opposite_sum {N : Type*} [AddCommGroup N] (s : Fin k→Bool) (H : Fin k→N) :
    signSum (fun i => !(s i)) H = -signSum s H := by
  change ∑ i, signed (!(s i)) (H i) = -∑ i, signed (s i) (H i)
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> simp [signed]

theorem isolate_sign {N : Type*} [AddCommGroup N] (H : Fin k→N) (j : Fin k) :
    signSum (fun _ => true) H - signSum (fun i => decide (i≠j)) H = 2 • H j := by
  unfold signSum
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j]
  · simp [signed,two_nsmul]
  · intro b _ hn
    simp [signed,hn]
  · simp

omit [Fintype U] in
theorem mass_psd (h : Price k U) (hf : feasible h) : h.1.PosSemidef := by
  let s (_:Fin k) := true
  have h1 : (h.1+signSum s h.2).PosSemidef := hf.2.2 s
  have h2 : (h.1+signSum (fun i => !(s i)) h.2).PosSemidef := hf.2.2 _
  rw [opposite_sum] at h2
  have hh := (h1.add h2).smul (show 0≤(2:ℝ)⁻¹ by norm_num)
  have he : (2:ℝ)⁻¹ • (h.1+signSum s h.2+(h.1+ -signSum s h.2))=h.1 := by module
  rwa [he] at hh

omit [Fintype U] in
theorem mass_ne_zero (h : Price k U) (hf : feasible h) (hn : h≠0) : h.1≠0 := by
  intro hz
  have he (s : Fin k→Bool) : signSum s h.2=0 := by
    have h1 : 0 ≤ h.1+signSum s h.2 := (hf.2.2 s).nonneg
    have h2 : 0 ≤ h.1+signSum (fun i => !(s i)) h.2 := (hf.2.2 _).nonneg
    rw [opposite_sum,hz,zero_add] at h2
    rw [hz,zero_add] at h1
    exact le_antisymm (neg_nonneg.mp h2) h1
  apply hn
  apply Prod.ext hz
  funext j
  have h0 := isolate_sign h.2 j
  rw [he,he,sub_zero,two_nsmul] at h0
  change h.2 j=0
  ext x y
  change h.2 j x y = 0
  have hh := congrFun (congrFun h0 x) y
  simp only [zero_apply,add_apply] at hh
  linear_combination (norm := ring) -(1/2:ℂ) * hh

/-- Complementary slackness for physical positive matrices; no
commutativity or invertibility is presumed. -/
theorem zero_sandwich [DecidableEq U] [DecidableEq V] (F : Sq U) (G : Sq V)
    (hF : F.PosSemidef) (hG : G.PosSemidef) (R : Matrix V U ℂ)
    (hz : pairing F (Rᴴ*G*R)=0) :
    G*R*F=0 := by
  let L := CFC.sqrt G
  let H := CFC.sqrt F
  have hL : L.IsHermitian := (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hH : H.IsHermitian := (CFC.sqrt_nonneg F).posSemidef.isHermitian
  have l2 : L*L=G := by simpa only [sq] using CFC.sq_sqrt G hG.nonneg
  have h2 : H*H=F := by simpa only [sq] using CFC.sq_sqrt F hF.nonneg
  have LZ : L*R*H=0 := by
    apply (hs_zero _).mp
    calc
      hs (L*R*H) = (H*(Rᴴ*(L*L)*R)*H).trace.re := by
        simp only [hs,conjTranspose_mul,hH.eq,hL.eq,Matrix.mul_assoc]
      _ = pairing F (Rᴴ*G*R) := by
        rw [l2,pairing,trace_mul_cycle,h2]
      _ = 0 := hz
  calc
    _ = L*(L*R*H)*H := by rw [← l2,← h2];simp only [Matrix.mul_assoc]
    _ = _ := by rw [LZ,Matrix.mul_zero,Matrix.zero_mul]

/-- Sum every actual slack of the same sign parent and the same channel. -/
theorem sum_slacks [DecidableEq U] [DecidableEq V] (K : E→Matrix V U ℂ) (hu : unitalKraus K)
    (G : (Fin k→Bool)→Sq V) (h1 : ∑ s, G s=1) (H : Price k U) :
    (∑ s, ∑ e, pairing (signPrice H s) ((K e)ᴴ*G s*K e)) =
      objective H (fun i => pullback K (∑ s, signed (s i) (G s))) := by
  classical
  have ae (P : Sq U) (s) : (∑ e, pairing P ((K e)ᴴ*G s*K e))=pairing P (pullback K (G s)) := by
    simp only [pairing,pullback_matrix,Matrix.mul_sum,trace_sum,Complex.re_sum]
  simp_rw [ae]
  have hs (P : Sq U) (s : Fin k→Bool) (i : Fin k) : pairing (signed (s i) P) (pullback K (G s)) =
      pairing P (pullback K (signed (s i) (G s))) := by
    cases s i <;> simp [signed,pairing,pullback_matrix]
  have ex (s : Fin k→Bool) : pairing (signPrice H s) (pullback K (G s)) =
      pairing H.1 (pullback K (G s)) + ∑ i, pairing (H.2 i) (pullback K (signed (s i) (G s))) := by
    simp only [signPrice,pairing,Matrix.add_mul,Matrix.sum_mul,trace_add,trace_sum,Complex.add_re,Complex.re_sum]
    exact congrArg _ (Finset.sum_congr rfl (fun i _ => hs _ s i))
  simp_rw [ex]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  have fold (P : Sq U) (J : (Fin k→Bool)→Sq V) :
      (∑ s, pairing P (pullback K (J s))) = pairing P (pullback K (∑ s, J s)) := by
    have he : pullback K (∑ s, J s) = ∑ s, pullback K (J s) := map_sum (pullHom K) J _
    simp only [he,pairing,Matrix.mul_sum,trace_sum,Complex.re_sum]
  simp_rw [fold]
  rw [h1,show pullback K 1=1 from hu]
  rfl

theorem physical_zero_slacks [DecidableEq U] [DecidableEq V] (K : E→Matrix V U ℂ)
    (hu : unitalKraus K) (G : (Fin k→Bool)→Sq V) (hg : ∀ s, (G s).PosSemidef) (h1 : ∑ s,G s=1)
    (H : Price k U) (hf : feasible H)
    (hz : objective H (fun i => pullback K (∑ s, signed (s i) (G s)))=0) :
    ∀ s e, G s*K e*signPrice H s=0 := by
  classical
  have hnn (s) (e) : 0≤pairing (signPrice H s) ((K e)ᴴ*G s*K e) :=
    trace_product_nonneg (hf.2.2 s) ((hg s).conjTranspose_mul_mul_same _)
  have htot := sum_slacks K hu G h1 H
  rw [hz] at htot
  intro s e
  apply zero_sandwich _ _ (hf.2.2 s) (hg s)
  exact le_antisymm ((Finset.single_le_sum (fun x _ => hnn s x) (Finset.mem_univ e)).trans
    ((Finset.single_le_sum (fun s _ => Finset.sum_nonneg (fun e _ => hnn s e)) (Finset.mem_univ s)).trans htot.le)) (hnn s e)

#print axioms mass_ne_zero
#print axioms physical_zero_slacks
end QuantumPublicationTargets.SupportComplement
