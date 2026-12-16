import MeasurementDualMatrices
import MeasurementSpectralSign
import Mathlib.Tactic.Module
/-! Exact CHSH normalization and symmetry replacement for incompatible binary pairs. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.PairNormalization
open MatrixSeparator TraceDual SpectralSign
variable {U : Type*} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
/-- Cyclicity with differently sized matrices; no normalized-trace factors. -/
theorem pairing_cycle {V : Type*} [Fintype V] (B : Sq V) (X : Matrix U V ℂ)
    (Y : Matrix V U ℂ) (A : Sq U) :
    pairing B (Y*A*X) = pairing (X*B*Y) A := by
  unfold pairing
  congr 1
  rw [← Matrix.mul_assoc B (Y*A) X,trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Given two matrix prices, normalizing their common interior mass yields
two contractions. The score is unchanged apart from controllable positive
regularization of the mass. -/
theorem normalized_contractions (A : Fin 2 → Sq U) (hb : ∀ i,binary (A i)) (hn : ¬compatible A) :
    ∃ W B D : Sq U, W.IsHermitian ∧ (1+B).PosSemidef ∧ (1-B).PosSemidef ∧
      (1+D).PosSemidef ∧ (1-D).PosSemidef ∧
      2*(W*W).trace.re + pairing B (W*(A 0+A 1)*W) + pairing D (W*(A 0-A 1)*W) < 0 := by
  classical
  obtain ⟨H,L,_,_,hp,he⟩ := dual_matrices A (fun i => binary_hermitian (hb i)) hn
  let X := L 0 + L 1
  let Y := L 0 - L 1
  have hx : (H+X).PosSemidef := by simpa [X,Fin.sum_univ_two,signed] using hp ![true,true]
  have hnx : (H-X).PosSemidef := by
    simpa [X,Fin.sum_univ_two,signed,sub_eq_add_neg,add_comm] using hp ![false,false]
  have hy : (H+Y).PosSemidef := by simpa [Y,Fin.sum_univ_two,signed,sub_eq_add_neg] using hp ![true,false]
  have hny : (H-Y).PosSemidef := by
    simpa [Y,Fin.sum_univ_two,signed,sub_eq_add_neg,add_comm] using hp ![false,true]
  have hp0 : H.PosSemidef := by
    have h := (hx.add hnx).smul (show 0 ≤ (2:ℝ)⁻¹ by norm_num)
    have e : (2:ℝ)⁻¹ • (H+X+(H-X))= H := by module
    rwa [e] at h
  let t := pairing H 1 + ∑ i, pairing (L i) (A i)
  have ht : t<0 := he
  let e := -t/((Fintype.card U:ℝ)+1)
  have hc : 0 < (Fintype.card U:ℝ)+1 := by positivity
  have hd : 0 < e := div_pos (neg_pos.mpr ht) hc
  have hsmall : t + e*(Fintype.card U:ℝ) < 0 := by
    have hmul : e*((Fintype.card U:ℝ)+1) = -t := div_mul_cancel₀ _ hc.ne'
    nlinarith
  let Z := H + e • (1:Sq U)
  have hdI : (e • (1:Sq U)).PosDef := PosDef.one.smul hd
  have hZ : Z.PosDef := PosDef.posSemidef_add hp0 hdI
  let W := CFC.sqrt Z
  have hW : W.PosSemidef := (CFC.sqrt_nonneg Z).posSemidef
  have hs : W*W = Z := by simpa only [sq] using CFC.sq_sqrt Z hZ.posSemidef.nonneg
  have hi : IsUnit W.det := by
    apply W.isUnit_iff_isUnit_det.mp
    apply (isUnit_pow_iff (n:=2) (by decide)).mp
    simpa only [sq,hs] using hZ.isUnit
  have hwi := W.mul_nonsing_inv hi
  have hiw := W.nonsing_inv_mul hi
  let B (K : Sq U) := W⁻¹*K*W⁻¹
  have invH : W⁻¹ᴴ = W⁻¹ := hW.inv.isHermitian.eq
  have undo (K : Sq U) : W*B K*W = K := by
    calc
      _ = (W*W⁻¹)*K*(W⁻¹*W) := by simp only [B,Matrix.mul_assoc]
      _ = _ := by rw [hwi,hiw,Matrix.one_mul,Matrix.mul_one]
  have norm_id : W⁻¹*Z*W⁻¹ = 1 := by
    rw [← hs,← Matrix.mul_assoc W⁻¹ W W,hiw,Matrix.one_mul,hwi]
  have con (K : Sq U) (hk : (H+K).PosSemidef) : (1+B K).PosSemidef := by
    have hz : (Z+K).PosSemidef := by
      simpa [Z,add_assoc,add_comm,add_left_comm] using hk.add hdI.posSemidef
    simpa only [invH,Matrix.mul_add,Matrix.add_mul,norm_id,B] using hz.conjTranspose_mul_mul_same W⁻¹
  have neg (K : Sq U) : B (-K) = -B K := by simp [B]
  refine ⟨W,B X,B Y,hW.isHermitian,con X hx,?_,con Y hy,?_,?_⟩
  · simpa only [neg,← sub_eq_add_neg] using con (-X) (by simpa only [← sub_eq_add_neg] using hnx)
  · simpa only [neg,← sub_eq_add_neg] using con (-Y) (by simpa only [← sub_eq_add_neg] using hny)
  · rw [pairing_cycle, pairing_cycle, undo, undo, hs]
    dsimp [t] at hsmall
    simp only [Fin.sum_univ_two,pairing,Matrix.mul_one] at hsmall
    simp [X,Y,Z,pairing,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.trace_add,Matrix.trace_sub] 
    linarith

/-- Actual CHSH separator with two Hermitian involutions on one common
finite space and one matrix W; no inverse, boundary or strict-feasibility
assumption remains. Both symmetries may be selected independently because
they enter linearly at fixed W. -/
theorem same_space_symmetries (A : Fin 2 → Sq U) (hb : ∀ i,binary (A i)) (hn : ¬compatible A) :
    ∃ W S T : Sq U, W.IsHermitian ∧ S.IsHermitian ∧ S*S=1 ∧ T.IsHermitian ∧ T*T=1 ∧
      2*(W*W).trace.re + pairing S (W*(A 0+A 1)*W) + pairing T (W*(A 0-A 1)*W) < 0 := by
  obtain ⟨W,B,D,hw,hbp,hbm,hdp,hdm,hn'⟩ := normalized_contractions A hb hn
  have herm {M : Sq U} (h : M.IsHermitian) : (W*M*W).IsHermitian := by
    change (W*M*W)ᴴ = _
    simp only [conjTranspose_mul,hw.eq,h.eq,Matrix.mul_assoc]
  obtain ⟨S,hS,hs,hsB⟩ := symmetry_minimizes _ (herm ((binary_hermitian (hb 0)).add (binary_hermitian (hb 1))))
  obtain ⟨T,hT,ht,htD⟩ := symmetry_minimizes _ (herm ((binary_hermitian (hb 0)).sub (binary_hermitian (hb 1))))
  exact ⟨W,S,T,hw,hS,hs,hT,ht,by linarith [hsB _ hbp hbm, htD _ hdp hdm]⟩
#print axioms normalized_contractions
#print axioms same_space_symmetries
end QuantumPublicationTargets.PairNormalization
