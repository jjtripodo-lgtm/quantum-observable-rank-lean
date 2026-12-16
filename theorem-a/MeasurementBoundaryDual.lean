import MeasurementBellTest
/-! Supporting dual for the genuine finite compatibility body at an exact
endpoint, obtained from strictly separating prices via a compact unit sphere. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open Matrix Set Filter
namespace QuantumPublicationTargets.BoundaryDual
open MatrixSeparator ConeSeparation TraceDual Bell
variable {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}

noncomputable local instance instMatrixCStar : CStarAlgebra (Sq U) where
noncomputable local instance instMatrixRealNorm : NormedSpace ℝ (Sq U) :=
  NormedSpace.restrictScalars ℝ ℂ _
abbrev Price (k : ℕ) (U : Type*) := Data k U

noncomputable def objective (h : Price k U) (A : Fin k→Sq U) : ℝ :=
  pairing h.1 1 + ∑ i, pairing (h.2 i) (A i)

def signPrice (h : Price k U) (s : Fin k → Bool) : Sq U :=
  h.1 + ∑ i, signed (s i) (h.2 i)

def feasible (h : Price k U) : Prop := h.1.IsHermitian ∧
  (∀ i, (h.2 i).IsHermitian) ∧ ∀ s, (signPrice h s).PosSemidef

theorem continuous_obj : Continuous (fun z : Price k U × (Fin k→Sq U) => objective z.1 z.2) := by
  unfold objective pairing
  simp only [Matrix.trace]
  fun_prop

omit [DecidableEq U] [Fintype U] in
theorem signPrice_smul (r : ℝ) (h : Price k U) (s) :
    signPrice (r • h) s = r • signPrice h s := by
  simp only [signPrice,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_add,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> simp [signed]

theorem objective_smul (r : ℝ) (h : Price k U) (A) : objective (r • h) A = r*objective h A := by
  simp [objective,pairing,Finset.mul_sum,mul_add]

omit [DecidableEq U] [Fintype U] in
theorem feasible_smul {h : Price k U} (hf : feasible h) {r : ℝ} (hr : 0≤r) : feasible (r • h) := by
  refine ⟨hf.1.smul (show IsSelfAdjoint r from rfl),fun i => (hf.2.1 i).smul (show IsSelfAdjoint r from rfl),fun s => ?_⟩
  rw [signPrice_smul]
  exact (hf.2.2 s).smul hr

omit [DecidableEq U] [Fintype U] in
theorem closed_hermitian : IsClosed {P : Sq U | P.IsHermitian} := by
  change IsClosed {P : Sq U | Pᴴ = P}
  apply isClosed_eq <;> fun_prop

omit [DecidableEq U] in
theorem closed_psd : IsClosed {P : Sq U | P.PosSemidef} := by
  simp_rw [← positive_iff_psd,positive,Set.setOf_and,Set.setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_eq <;> fun_prop
  · apply isClosed_iInter
    intro x
    apply isClosed_le continuous_const
    fun_prop

omit [DecidableEq U] in
theorem closed_feasible : IsClosed {h : Price k U | feasible h} := by
  simp only [feasible,Set.setOf_and,Set.setOf_forall]
  refine (closed_hermitian.preimage continuous_fst).inter (IsClosed.inter ?_ ?_)
  · apply isClosed_iInter
    intro i
    apply closed_hermitian.preimage
    change Continuous (fun h : Price k U => h.2 i)
    fun_prop
  · apply isClosed_iInter
    intro s
    apply closed_psd.preimage
    change Continuous (fun h : Price k U => h.1 + ∑ i, signed (s i) (h.2 i))
    apply Continuous.add continuous_fst
    apply continuous_finsetSum
    intro i _
    cases hi : s i <;> simp [signed] <;> fun_prop

theorem objective_parent (h : Price k U) (hf : feasible h) (A : Fin k → Sq U)
    (hc : compatible A) : 0 ≤ objective h A := by
  classical
  obtain ⟨G,hG,h1,hm⟩ := hc
  let r (s : Fin k → Bool) := pairing (signPrice h s) (G s)
  have hr : 0 ≤ ∑ s, r s := Finset.sum_nonneg fun s _ =>
    trace_product_nonneg (hf.2.2 s) ((positive_iff_psd _).mp (hG s))
  have he : ∑ s, r s = objective h A := by
    have hs (s : Fin k→Bool) : r s = pairing h.1 (G s) + ∑ i,
        pairing (h.2 i) (if s i then G s else -G s) := by
      simp only [r,signPrice,pairing,Matrix.add_mul,Matrix.sum_mul,trace_add,trace_sum,Complex.add_re,Complex.re_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all [signed]
    simp_rw [hs]
    rw [Finset.sum_add_distrib,Finset.sum_comm]
    unfold objective pairing
    simp_rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum]
    rw [h1]
    simp_rw [hm]
  rwa [← he]

/-- Every compatible limit of incompatible finite Hermitian tuples has a
nonzero feasible Hermitian supporting tuple at exactly zero score. -/
theorem supporting_price (A : Fin k→Sq U) (hc : compatible A)
    {B : ℕ → Fin k→Sq U} (hB : ∀ n i, (B n i).IsHermitian) (hin : ∀ n, ¬compatible (B n))
    (ht : Tendsto B atTop (𝓝 A)) :
    ∃ h : Price k U, h ≠ 0 ∧ feasible h ∧ objective h A = 0 := by
  classical
  choose Q H herm0 herm psd neg using fun n => dual_matrices (B n) (hB n) (hin n)
  let V (n : ℕ) : Price k U := (Q n, H n)
  have nz (n : ℕ) : V n ≠ 0 := by
    intro he
    have hn : objective (V n) (B n) < 0 := neg n
    rw [he] at hn
    simp [objective,pairing] at hn
  let X (n : ℕ) := ‖V n‖⁻¹ • V n
  have h1 (n : ℕ) : ‖X n‖=1 := by
    rw [show X n = ‖V n‖⁻¹ • V n from rfl, norm_smul, Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz n))]
  have hfe (n : ℕ) : feasible (X n) :=
    feasible_smul (h := V n) ⟨herm0 n,herm n,psd n⟩ (inv_nonneg.mpr (norm_nonneg _))
  have hneg (n : ℕ) : objective (X n) (B n) < 0 := by
    change objective (‖V n‖⁻¹ • V n) (B n) < 0
    rw [objective_smul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (nz n))) (neg n)
  have hx (n : ℕ) : X n ∈ Metric.sphere (0 : Price k U) 1 := by simpa using h1 n
  obtain ⟨h,hs,f,hf,lim⟩ := (isCompact_sphere (0 : Price k U) 1).tendsto_subseq hx
  have hfe' : feasible h := closed_feasible.mem_of_tendsto lim (Eventually.of_forall fun n => hfe (f n))
  have ho := continuous_obj.continuousAt.tendsto.comp (lim.prodMk_nhds (ht.comp hf.tendsto_atTop))
  have hh : objective h A ≤ 0 := le_of_tendsto ho (Eventually.of_forall fun n => (hneg (f n)).le)
  refine ⟨h,?_,hfe',le_antisymm hh (objective_parent h hfe' A hc)⟩
  intro e
  simp [e] at hs

#print axioms objective_parent
#print axioms supporting_price
end QuantumPublicationTargets.BoundaryDual
