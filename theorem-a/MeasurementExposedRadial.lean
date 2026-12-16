import MeasurementExposedCriterion
/-! Exact radial endpoint detection and whitening for general exposed sign frames. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology
open Matrix Filter
namespace QuantumPublicationTargets.ExposedRadial
open TraceDual SupportComplement ExposedSystem ExposedCriterion BoundaryDual MatrixSeparator
open Transport AssistedUpper ConeSeparation PauliBank
variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
variable [DecidableEq U] [DecidableEq V] {k : ℕ}

def unitScale {V : Type*} [Fintype V] [DecidableEq V] {k:ℕ}
    (A : Fin k→Sq V) {U E : Type*} [Fintype U] [Fintype E] [DecidableEq U]
    (K : E→Matrix V U ℂ) : Prop :=
  ∀ t:ℝ, 0≤t → (∀ i, binary (radial A t i)) →
    (compatible (radial A t) ↔ compatible (fun i => pullback K (radial A t i)))

theorem strict_negative {A : Fin k→Sq V} (H : Price k V) (hf : feasible H)
    (h0 : 0<pairing H.1 1) (hz : objective H A=0) (t : ℝ) (ht : 1<t) :
    ¬compatible (radial A t) := by
  intro hc
  have hh := objective_parent H hf _ hc
  have e : objective H (radial A t) = pairing H.1 1 + t*∑ i, pairing (H.2 i) (A i) := by
    unfold objective radial pairing
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [e] at hh
  unfold objective at hz
  nlinarith [mul_pos (sub_pos.mpr ht) h0]

/-- Whitened witness only on the output. In particular the supporting dual
on the unknown input side need not be strictly positive or invertible. -/
theorem output_dual [Nonempty V] (Q : Sq V) (hQ : Q.IsHermitian) (hi : IsUnit Q.det)
    (P : (Fin k→Bool)→Sq V) (C : Fin k→Sq V) (hc : ∀ i,(C i).IsHermitian)
    (he : ∀ s,P s*signSum s C= -P s)
    (pos : ∀ s, (1+signSum s C).PosSemidef) (G : (Fin k→Bool)→Sq V)
    (hg : ∀ s,G s=Q*P s*Q) (hs : ∑ s,G s=1) :
    ∃ H : Price k V, feasible H ∧ 0<pairing H.1 1 ∧ objective H (parentBank G)=0 := by
  let Y := Q⁻¹
  have hY : Y.IsHermitian := hQ.inv
  have yq : Y*Q=1 := Q.nonsing_inv_mul hi
  have qy : Q*Y=1 := Q.mul_nonsing_inv hi
  let H : Price k V := (Y*Y,fun i => Y*C i*Y)
  have sd (s : Fin k→Bool) : signPrice H s = Y*(1+signSum s C)*Y := by
    change Y*Y+signSum s (fun i => Y*C i*Y)=_
    rw [← signed_mul_right,← signed_mul_left,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one]
  have hfe : feasible H := by
    refine ⟨?_,fun i => ?_,fun s => ?_⟩
    · change (Y*Y)ᴴ=Y*Y
      rw [conjTranspose_mul,hY.eq]
    · change (Y*C i*Y)ᴴ=Y*C i*Y
      simp only [conjTranspose_mul,hY.eq,(hc i).eq,Matrix.mul_assoc]
    · rw [sd]
      simpa only [hY.eq] using (pos s).conjTranspose_mul_mul_same Y
  have hn : Y≠0 := by
    intro hy
    simp [hy] at yq
  have ht : 0 < pairing H.1 1 := by
    have h := lt_of_le_of_ne (PhysicalSquares.hs_nonnegative Y)
      (Ne.symm (fun h => hn ((PhysicalSquares.hs_zero Y).mp h)))
    simpa only [H,pairing,Matrix.mul_one,PhysicalSquares.hs,hY.eq] using h
  refine ⟨H,hfe,ht,?_⟩
  let Iden (_ : Unit) : Sq V := 1
  have hI : unitalKraus Iden := by simp [unitalKraus,pullback_matrix,Iden]
  have hR (A : Sq V) : pullback Iden A=A := by simp [pullback_matrix,Iden]
  have e := sum_slacks Iden hI G hs H
  simp only [Iden,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Fintype.sum_unique,hR] at e
  unfold parentBank
  rw [← e]
  apply Finset.sum_eq_zero
  intro s _
  have pk : P s*(1+signSum s C)=0 := by rw [Matrix.mul_add,Matrix.mul_one,he,add_neg_cancel]
  have k' : G s*signPrice H s=0 := by
    rw [hg,sd]
    calc
      _ = Q*(P s*(Q*Y)*(1+signSum s C))*Y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [qy,Matrix.mul_one,pk,Matrix.mul_zero,Matrix.zero_mul]
  rw [pairing,trace_mul_comm,k']
  simp

/-- Unassisted exact radial detection from finite output certificates
with one strictly valid physical point beyond the exposed threshold. -/
theorem detects [Nonempty V] (K : E→Matrix V U ℂ) (hu : unitalKraus K)
    (Q : Sq V) (hQ : Q.IsHermitian) (hi : IsUnit Q.det)
    (P : (Fin k→Bool)→Sq V) (C : Fin k→Sq V) (hc : ∀ i,(C i).IsHermitian)
    (hp : ∀ s,(P s).PosSemidef) (he : ∀ s,P s*signSum s C= -P s)
    (pos : ∀ s,(1+signSum s C).PosSemidef)
    (sep : separatingRows P) (com : scalarCommutant C) (G : (Fin k→Bool)→Sq V)
    (hg : ∀ s,G s=Q*P s*Q) (hs : ∑ s,G s=1) (δ : ℝ) (hd : 0<δ)
    (valid : ∀ t : ℝ, 1≤t → t≤1+δ → ∀ i,binary (radial (parentBank G) t i))
    (hr : unitScale (parentBank G) K) : fullCode K := by
  obtain ⟨H,hf,h0,hz⟩ := output_dual Q hQ hi P C hc he pos G hg hs
  let t (n : ℕ) : ℝ := 1+δ*(1/((n:ℝ)+1))
  have hR (n : ℕ) : 1<t n ∧ t n≤1+δ := by
    have hn : 0<(n:ℝ)+1 := by positivity
    have h' : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ hn).mpr (by simp)
    refine ⟨lt_add_of_pos_right _ (mul_pos hd (one_div_pos.mpr hn)),?_⟩
    dsimp [t]
    linarith [mul_le_mul_of_nonneg_left h' hd.le]
  have tlim : Tendsto t atTop (𝓝 1) := by
    simpa [t] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul δ).const_add 1
  let B (n : ℕ) (i:Fin k) := t n • pullback K (parentBank G i)
  have beq (n i) : pullback K (radial (parentBank G) (t n) i)=B n i := pullback_smul K (t n) _
  have bin (n i) : binary (radial (parentBank G) (t n) i) := valid _ (hR n).1.le (hR n).2 i
  have bbad (n) : ¬compatible (B n) := by
    intro hb
    apply strict_negative H hf h0 hz _ (hR n).1
    apply (hr _ (zero_le_one.trans (hR n).1.le) (bin n)).mpr
    simpa only [beq] using hb
  have gpos (s) : (G s).PosSemidef := by
    rw [hg]
    simpa only [hQ.eq] using (hp s).conjTranspose_mul_mul_same Q
  apply detection_of_exposed K hu Q hi P C hc he sep com G hg gpos hs B _ bbad
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa only [one_smul] using tlim.smul_const (pullback K (parentBank G i))
  · intro n i
    exact binary_hermitian (beq n i ▸ binary_pull K hu (bin n i))

#print axioms output_dual
#print axioms detects
end QuantumPublicationTargets.ExposedRadial
