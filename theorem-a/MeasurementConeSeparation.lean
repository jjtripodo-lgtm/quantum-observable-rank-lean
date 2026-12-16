import MeasurementChannelTransport
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.LocallyConvex.WithSeminorms
/-! Closed-cone separation for literal finite binary joint measurements. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open Matrix Set
namespace QuantumPublicationTargets.ConeSeparation
variable {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}

noncomputable local instance instMatrixCStar : CStarAlgebra (Sq U) where
noncomputable local instance instMatrixRealNorm : NormedSpace ℝ (Sq U) :=
  NormedSpace.restrictScalars ℝ ℂ _

omit [DecidableEq U] in
theorem positive_iff_psd (A : Sq U) : positive A ↔ A.PosSemidef := by
  rw [Transport.positive_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right (fun hH => ⟨?_,fun h x => (Complex.nonneg_iff.mp (h x)).1⟩)
  intro h x
  refine Complex.nonneg_iff.mpr ⟨h x,?_⟩
  have he := star_dotProduct x (A *ᵥ x)
  rw [star_mulVec,hH.eq,← dotProduct_mulVec] at he
  have hi := congrArg Complex.im he
  simp at hi
  linarith

abbrev Data (k : ℕ) (U : Type*) := Sq U × (Fin k → Sq U)
abbrev Parents (k : ℕ) (U : Type*) := (Fin k → Bool) → Sq U

/-- Parent mass and signed binary marginals, with no normalization imposed. -/
noncomputable def moments : Parents k U →ₗ[ℝ] Data k U where
  toFun G := (∑ s, G s, fun i => ∑ s, if s i then G s else -G s)
  map_add' G F := by
    apply Prod.ext
    · exact Finset.sum_add_distrib
    · funext i
      change (∑ s, if s i then G s + F s else -(G s+F s)) = _+_
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp_all [add_comm]
  map_smul' t G := by
    apply Prod.ext
    · change (∑ s, t • G s) = t • ∑ s, G s
      rw [Finset.smul_sum]
    · funext i
      change (∑ s, if s i then t • G s else -(t • G s)) = t • _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp_all

def cone (k : ℕ) (U : Type*) [Fintype U] : Set (Data k U) :=
  moments '' {G | ∀ s, 0 ≤ G s}

theorem norm_parent (G : Parents k U) (h : ∀ s, 0 ≤ G s) :
    ‖G‖ ≤ ‖moments G‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro s
  apply le_trans _ (norm_fst_le (moments G))
  apply CStarAlgebra.norm_le_norm_of_nonneg_of_le (h s)
  exact Finset.single_le_sum (fun t _ => h t) (Finset.mem_univ s)

set_option backward.isDefEq.respectTransparency false in
theorem cone_closed : IsClosed (cone k U) := by
  classical
  have hc : IsClosed {G : Parents k U | ∀ s, 0 ≤ G s} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro s
    simp_rw [Matrix.nonneg_iff_posSemidef, ← positive_iff_psd, positive,
      Set.setOf_and, Set.setOf_forall]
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
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let R := ‖x‖+1
  let C := Metric.closedBall (0 : Parents k U) R ∩ {G | ∀ s, 0 ≤ G s}
  have hC : IsCompact ((moments : Parents k U →ₗ[ℝ] Data k U) '' C) :=
    ((isCompact_closedBall _ _).inter_right hc).image (LinearMap.continuous_of_finiteDimensional _)
  have hout : x ∉ moments '' C := by
    rintro ⟨G,hG,rfl⟩
    exact hx ⟨G,hG.2,rfl⟩
  have hin : x ∈ Metric.ball (0 : Data k U) R := by simp [Metric.mem_ball,R]
  apply Filter.mem_of_superset (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hin) (hC.isClosed.isOpen_compl.mem_nhds hout))
  rintro y ⟨hy,ho⟩ ⟨G,hG,rfl⟩
  apply ho
  refine ⟨G,⟨?_,hG⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_parent G hG).trans (by simpa [Metric.mem_ball] using (show dist (moments G) 0 < R from hy).le)

theorem cone_convex : Convex ℝ (cone k U) := by
  rintro x ⟨G,hG,rfl⟩ y ⟨T,hT,rfl⟩ a b ha hb _
  refine ⟨a • G + b • T,fun s => add_nonneg (smul_nonneg ha (hG s)) (smul_nonneg hb (hT s)),?_⟩
  simp

theorem mem_cone_iff (A : Fin k → Sq U) : (1,A) ∈ cone k U ↔ compatible A := by
  constructor
  · rintro ⟨G,hG,he⟩
    exact ⟨G,fun s => (positive_iff_psd _).2 (hG s).posSemidef,congrArg Prod.fst he,
      fun i => congrFun (congrArg Prod.snd he) i⟩
  · rintro ⟨G,hG,h1,hm⟩
    exact ⟨G,fun s => ((positive_iff_psd _).1 (hG s)).nonneg,Prod.ext h1 (funext hm)⟩

/-- A strict full-size dual witness exists for every incompatible tuple,
without a Slater/attainment assumption. This is not a rank-two witness. -/
theorem dual_separator (A : Fin k → Sq U) (hn : ¬compatible A) :
    ∃ f : Data k U →L[ℝ] ℝ, f (1,A) < 0 ∧ ∀ y ∈ cone k U, 0 ≤ f y := by
  letI : LocallyConvexSpace ℝ (Data k U) := NormedSpace.toLocallyConvexSpace
  obtain ⟨f,c,ha,hc⟩ := geometric_hahn_banach_point_closed (cone_convex (U:=U) (k:=k))
    cone_closed (fun h => hn ((mem_cone_iff A).1 h))
  have hz : 0 ∈ cone k U := ⟨0,fun _ => le_rfl,map_zero moments⟩
  have hc0 := hc 0 hz
  rw [map_zero] at hc0
  refine ⟨f,ha.trans hc0,?_⟩
  rintro y ⟨G,hG,rfl⟩
  by_contra! h
  let t := (c-1)/f (moments G)
  have ht : 0 ≤ t := div_nonneg_of_nonpos (by linarith) h.le
  have hh := hc (moments (t • G)) ⟨t • G,fun s => smul_nonneg ht (hG s),rfl⟩
  simp only [map_smul,smul_eq_mul] at hh
  change c < (c-1)/f (moments G) * f (moments G) at hh
  rw [div_mul_cancel₀ _ h.ne] at hh
  linarith
#print axioms positive_iff_psd
#print axioms cone_closed
#print axioms dual_separator
end QuantumPublicationTargets.ConeSeparation
