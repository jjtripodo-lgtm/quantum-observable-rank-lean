import MeasurementBoundaryDual
/-! Nonzero attained finite-dimensional CHSH witness at a limiting pair. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open Matrix Set Filter
namespace QuantumPublicationTargets.CHSHLimit
open PairNormalization TraceDual BoundaryDual
variable {U : Type*} [Fintype U] [DecidableEq U]

noncomputable local instance instMatrixCStar : CStarAlgebra (Sq U) where
noncomputable local instance instMatrixRealNorm : NormedSpace ℝ (Sq U) :=
  NormedSpace.restrictScalars ℝ ℂ _
abbrev Triple (U : Type*) := Sq U × Sq U × Sq U
noncomputable def value (P : Triple U) (A : Fin 2→Sq U) : ℝ :=
  2*(P.1*P.1).trace.re + pairing P.2.1 (P.1*(A 0+A 1)*P.1) +
    pairing P.2.2 (P.1*(A 0-A 1)*P.1)

def frame (P : Triple U) : Prop := ‖P.1‖=1 ∧ P.1.IsHermitian ∧
  P.2.1.IsHermitian ∧ P.2.1*P.2.1=1 ∧ P.2.2.IsHermitian ∧ P.2.2*P.2.2=1

omit [DecidableEq U] in
theorem continuous_value : Continuous (fun z : Triple U × (Fin 2→Sq U) => value z.1 z.2) := by
  unfold value pairing Matrix.trace
  fun_prop

theorem closed_frame : IsClosed {P : Triple U | frame P} := by
  simp only [frame,Set.setOf_and]
  refine (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter ?_
  refine (closed_hermitian.preimage continuous_fst).inter ?_
  refine (closed_hermitian.preimage (continuous_fst.comp continuous_snd)).inter ?_
  refine (isClosed_eq ?_ continuous_const).inter ?_
  · fun_prop
  refine (closed_hermitian.preimage (continuous_snd.comp continuous_snd)).inter ?_
  apply isClosed_eq _ continuous_const
  fun_prop

theorem unit_norm_bound (S : Sq U) (hS : S.IsHermitian) (hs : S*S=1) : ‖S‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x:=S)
  change ‖Sᴴ*S‖=_ at h
  rw [hS.eq,hs] at h
  cases isEmpty_or_nonempty U with
  | inl hi => simp [Subsingleton.elim S 0]
  | inr hn =>
    rw [norm_one] at h
    nlinarith [norm_nonneg S]

theorem limiting_symmetries {B : ℕ→Fin 2→Sq U} {A : Fin 2→Sq U}
    (hbin : ∀ n i, binary (B n i)) (hbad : ∀ n, ¬compatible (B n))
    (ht : Tendsto B atTop (𝓝 A)) :
    ∃ W S T : Sq U, W≠0 ∧ W.IsHermitian ∧ S.IsHermitian ∧ S*S=1 ∧ T.IsHermitian ∧ T*T=1 ∧
    2*(W*W).trace.re + pairing S (W*(A 0+A 1)*W) + pairing T (W*(A 0-A 1)*W) ≤ 0 := by
  classical
  choose W S T hw hS hs hT hT2 neg using fun n => same_space_symmetries (B n) (hbin n) (hbad n)
  have nz (n : ℕ) : W n ≠ 0 := by
    intro hz
    have h := neg n
    simp [hz,pairing] at h
  let t n := ‖W n‖⁻¹
  let P (n : ℕ) : Triple U := (t n • W n, S n, T n)
  have hp (n : ℕ) : frame (P n) := by
    refine ⟨?_, (hw n).smul (show IsSelfAdjoint (t n) from rfl),hS n,hs n,hT n,hT2 n⟩
    change ‖‖W n‖⁻¹ • W n‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz n))]
  have hneg (n : ℕ) : value (P n) (B n) < 0 := by
    calc
      _ = t n ^ 2 * (2*(W n*W n).trace.re + pairing (S n) (W n*(B n 0+B n 1)*W n) +
          pairing (T n) (W n*(B n 0-B n 1)*W n)) := by
        simp only [value,P,pairing,Matrix.smul_mul,Matrix.mul_smul,trace_smul, Complex.real_smul,
          Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        ring
      _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr (nz n)))) (neg n)
  have hb (n : ℕ) : P n ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
    exact ⟨(hp n).1.le, unit_norm_bound (S n) (hS n) (hs n), unit_norm_bound (T n) (hT n) (hT2 n)⟩
  obtain ⟨p,_,f,hf,lim⟩ := (isCompact_closedBall (0 : Triple U) 1).tendsto_subseq hb
  have hframe := closed_frame.mem_of_tendsto lim (Eventually.of_forall (fun n => hp (f n)))
  obtain ⟨hon,hw',hs',hss,ht',htt⟩ := hframe
  have hlim := continuous_value.continuousAt.tendsto.comp (lim.prodMk_nhds (ht.comp hf.tendsto_atTop))
  refine ⟨p.1,p.2.1,p.2.2,?_,hw',hs',hss,ht',htt,le_of_tendsto hlim (Eventually.of_forall (fun i => (hneg (f i)).le))⟩
  intro z
  simp [z] at hon

#print axioms limiting_symmetries
end QuantumPublicationTargets.CHSHLimit
