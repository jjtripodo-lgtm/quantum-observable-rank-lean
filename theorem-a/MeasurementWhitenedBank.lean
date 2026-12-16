import MeasurementExposedRadial
/-! Make an exact normalized bank from finite output geometry. Strict
binary margins are derived from positive-definite signed-sector sums. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator
open Matrix
namespace QuantumPublicationTargets.WhitenedBank
open SupportComplement ExposedSystem ExposedCriterion ExposedRadial BoundaryDual
open Transport ConeSeparation MatrixSeparator PauliBank
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k:ℕ}
noncomputable local instance instMatrixCStar : CStarAlgebra (Sq V) where

theorem positive_margin (M : Sq V) (p : M.PosDef) : ∃ r:ℝ, 0<r ∧ (r • (1:Sq V)) ≤ M := by
  have h := p.isStrictlyPositive
  obtain ⟨r,hr,he⟩ := (CFC.exists_pos_algebraMap_le_iff h.isSelfAdjoint).mpr fun t ht => h.spectrum_pos ht
  exact ⟨r,hr,by simpa only [Algebra.algebraMap_eq_smul_one] using he⟩

theorem strict_valid (A : Fin k→Sq V) (h : ∀ i,(1+A i).PosDef ∧ (1-A i).PosDef) :
    ∃ δ:ℝ, 0<δ ∧ ∀ t:ℝ, 1≤t → t≤1+δ → ∀ i,binary (radial A t i) := by
  classical
  rcases isEmpty_or_nonempty (Fin k) with h0|h0
  · exact ⟨1,zero_lt_one,fun _ _ _ i => isEmptyElim i⟩
  choose r hr hpr using fun i => positive_margin _ (h i).1
  choose z hz hpz using fun i => positive_margin _ (h i).2
  let m i := min (r i) (z i)
  obtain ⟨i0,_,hm⟩:=Finset.exists_min_image (Finset.univ : Finset (Fin k)) m Finset.univ_nonempty
  let δ := m i0
  have hd : 0<δ := lt_min (hr _) (hz _)
  refine ⟨δ,hd,fun t ht hhi i => ?_⟩
  have bound {Y : Sq V} {u:ℝ} (hu : 0≤u) (hY : u • (1:Sq V)≤Y) (hud : δ≤u) :
      0≤ t • Y - (t-1) • (1 : Sq V) := by
    apply sub_nonneg.mpr
    calc
      _ ≤ (t*u) • (1:Sq V) := by
        exact smul_le_smul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hu]) zero_le_one
      _ = t • (u • (1:Sq V)) := by rw [smul_smul]
      _ ≤ _ := smul_le_smul_of_nonneg_left hY (zero_le_one.trans ht)
  have b1 := bound (hr i).le (hpr i) ((hm i (Finset.mem_univ i)).trans (min_le_left ..))
  have b2 := bound (hz i).le (hpz i) ((hm i (Finset.mem_univ i)).trans (min_le_right ..))
  have e1 : t • (1+A i) - (t-1) • (1:Sq V)=1+t • A i := by module
  have e2 : t • (1-A i) - (t-1) • (1:Sq V)=1-t • A i := by module
  rw [e1] at b1
  rw [e2] at b2
  exact ⟨(positive_iff_psd _).mpr b1.posSemidef,(positive_iff_psd _).mpr b2.posSemidef⟩

structure Geometry (k : ℕ) (V : Type*) [Fintype V] [DecidableEq V] where
  P : (Fin k→Bool)→Sq V
  C : Fin k→Sq V
  pos : ∀ s,(P s).PosSemidef
  mass : (∑ s,P s).PosDef
  herm : ∀ i,(C i).IsHermitian
  priced : ∀ s,(1+signSum s C).PosSemidef
  exposed : ∀ s,P s*signSum s C= -P s
  rowRank : separatingRows P
  commutant : scalarCommutant C
  strict : ∀ i, ((∑ s, P s)+parentBank P i).PosDef ∧ ((∑ s,P s)-parentBank P i).PosDef

theorem normalized_data (g : Geometry k V) :
    ∃ (Q : Sq V) (G : (Fin k→Bool)→Sq V) (δ:ℝ),
      Q.IsHermitian ∧ IsUnit Q.det ∧ (∀ s,G s=Q*g.P s*Q) ∧ ∑ s,G s=1 ∧
      0<δ ∧ ∀ t:ℝ, 1≤t → t≤1+δ → ∀ i, binary (radial (parentBank G) t i) := by
  let S := ∑ s,g.P s
  let T := CFC.sqrt S
  have ht : T.PosSemidef := (CFC.sqrt_nonneg S).posSemidef
  have h2 : T*T=S := by simpa only [sq] using CFC.sq_sqrt S g.mass.posSemidef.nonneg
  have hT : IsUnit T := by
    apply (isUnit_pow_iff (n:=2) (by decide)).mp
    simpa only [sq,h2] using g.mass.isUnit
  let Q := T⁻¹
  have hi : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hT
  have hQ : Q.IsHermitian := ht.inv.isHermitian
  have hunit : IsUnit Q := Matrix.isUnit_nonsing_inv_iff.mpr hT
  let G (s : Fin k→Bool) := Q*g.P s*Q
  have h1 : ∑ s,G s=1 := by
    rw [show (∑ s,G s)=Q*S*Q from by simp only [S,G,Matrix.mul_sum,Matrix.sum_mul],← h2,← Matrix.mul_assoc Q T T,
        show Q*T=1 from T.nonsing_inv_mul hi,Matrix.one_mul,show T*Q=1 from T.mul_nonsing_inv hi]
  have norm := h1
  rw [show (∑ s,G s)=Q*S*Q from by simp only [S,G,Matrix.mul_sum,Matrix.sum_mul]] at norm
  have hbank (i : Fin k) : parentBank G i=Q*parentBank g.P i*Q := by
    unfold parentBank
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    cases s i <;> simp [G,signed]
  have pd {H : Sq V} (h : H.PosDef) : (Q*H*Q).PosDef := by
    simpa only [hQ.eq] using h.conjTranspose_mul_mul_same (B := Q) (mulVec_injective_of_isUnit hunit)
  have hpm (i : Fin k) : (1+parentBank G i).PosDef ∧ (1-parentBank G i).PosDef := by
    have p : (S+parentBank g.P i).PosDef := (g.strict i).1
    have n : (S-parentBank g.P i).PosDef := (g.strict i).2
    exact ⟨by simpa only [Matrix.mul_add,Matrix.add_mul,norm,← hbank] using pd p,
           by simpa only [Matrix.mul_sub,Matrix.sub_mul,norm,← hbank] using pd n⟩
  obtain ⟨δ,hd,hv⟩ := strict_valid (parentBank G) hpm
  exact ⟨Q,G,δ,hQ,Q.isUnit_iff_isUnit_det.mp hunit,fun _ => rfl,h1,hd,hv⟩

/-- A finite normalized system on a fixed output dimension gives one bank
that characterizes a full noiseless code in arbitrary input/environment. -/
theorem common_unassisted_bank (g : Geometry k V) :
    ∃ B : Fin k→Sq V, (∀ i,binary (B i)) ∧
      ∀ (D e:ℕ) (K : Fin e→Matrix V (Fin D) ℂ), unitalKraus K →
        (unitScale B K ↔ fullCode K) := by
  obtain ⟨Q,G,δ,hQ,hi,hg,hs,hδ,hv⟩:=normalized_data g
  refine ⟨parentBank G,?_,fun _ _ K hu => ⟨?_,?_⟩⟩
  · intro i
    simpa only [radial,Complex.ofReal_one,one_smul] using hv 1 le_rfl (by linarith) i
  · exact detects K hu Q hQ hi g.P g.C g.herm g.pos g.exposed g.priced g.rowRank g.commutant G hg hs δ hδ hv
  · intro h t _ _
    exact compatible_iff_of_fullCode K hu h _

#print axioms normalized_data
#print axioms common_unassisted_bank
end QuantumPublicationTargets.WhitenedBank
