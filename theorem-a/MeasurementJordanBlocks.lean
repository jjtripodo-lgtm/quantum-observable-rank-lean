import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! The finite complex two-symmetry Jordan lemma, a standard ingredient
in the qubit-compression theorem (not a new research claim). -/
open scoped InnerProductSpace BigOperators
open Module Submodule
namespace QuantumPublicationMeasurement.Jordan
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def Invariant (A : Module.End ℂ V) (U : Submodule ℂ V) := ∀ x ∈ U, A x ∈ U

omit [FiniteDimensional ℂ V] in
theorem invariant_perp {A : Module.End ℂ V} (hA : A.IsSymmetric) {U : Submodule ℂ V}
    (hU : Invariant A U) : Invariant A Uᗮ := by
  intro x hx y hy
  rw [← hA y x]
  exact hx (A y) (hU y hy)

/-- Any nonzero common invariant subspace contains a nonzero common invariant
subspace of dimension ≤2. No commutation assumption is made. -/
theorem two_block_inside (S T : Module.End ℂ V)
    (hs : ∀ x, S (S x) = x) (ht : ∀ x, T (T x) = x)
    {K : Submodule ℂ V} (hn : K ≠ ⊥) (sK : Invariant S K) (tK : Invariant T K) :
    ∃ U : Submodule ℂ V, U ≤ K ∧ U ≠ ⊥ ∧ finrank ℂ U ≤ 2 ∧
      Invariant S U ∧ Invariant T U := by
  classical
  letI : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hn
  let N := (S.restrict sK).comp (T.restrict tK)
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue N
  obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
  let w : V := v
  have hws : S (T w) = μ • w := congrArg Subtype.val hv.apply_eq_smul
  have he : w ≠ 0 := fun hz => hv.2 (Subtype.ext hz)
  have htw : T w = μ • S w := by
    have eq := congrArg S hws
    simpa only [hs, map_smul] using eq
  have hm : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at htw
    apply he
    rw [← ht w, htw, map_zero]
  have htSw : T (S w) = μ⁻¹ • w := by
    have eq := congrArg T htw
    rw [ht, map_smul] at eq
    simpa only [inv_smul_smul₀ hm] using (congrArg (fun x : V => μ⁻¹ • x) eq).symm
  let U : Submodule ℂ V := Submodule.span ℂ {w,S w}
  have hw : w ∈ U := subset_span (by simp)
  have hsw : S w ∈ U := subset_span (by simp)
  have hUK : U ≤ K := by
    apply Submodule.span_le.mpr
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨v.property,sK _ v.property⟩
  have hup : finrank ℂ U ≤ 2 := by
    have := finrank_span_le_card (R := ℂ) ({w,S w} : Set V)
    exact this.trans (by simp; exact Finset.card_le_two)
  have inv (F : Module.End ℂ V) (hw' : F w ∈ U) (hsw' : F (S w) ∈ U) :
      Invariant F U := by
    have hsub : U ≤ U.comap F := Submodule.span_le.mpr (by
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
      exact ⟨hw',hsw'⟩)
    exact fun _ hx => hsub hx
  refine ⟨U,hUK,fun hz => he (by simpa [hz] using hw),hup,inv S hsw ?_,inv T ?_ ?_⟩
  · simpa only [hs] using hw
  · rw [htw]; exact U.smul_mem _ hsw
  · rw [htSw]; exact U.smul_mem _ hw

/-- Orthogonal finite block decomposition; a useful output interface for a
Bell witness that splits over invariant blocks. -/
theorem jordan_blocks_in (S T : Module.End ℂ V) (sH : S.IsSymmetric) (tH : T.IsSymmetric)
    (hs : ∀ x, S (S x) = x) (ht : ∀ x, T (T x) = x)
    (K : Submodule ℂ V) (sK : Invariant S K) (tK : Invariant T K) :
    ∃ F : Finset (Submodule ℂ V),
      F.sup id = K ∧
      (∀ U ∈ F, U ≠ ⊥ ∧ finrank ℂ U ≤ 2 ∧ Invariant S U ∧ Invariant T U) ∧
      ∀ U ∈ F, ∀ W ∈ F, U ≠ W → U ≤ Wᗮ := by
  classical
  by_cases hK : K = ⊥
  · subst K; exact ⟨∅,by simp,by simp,by simp⟩
  obtain ⟨U,hUK,hU,hd,sU,tU⟩ := two_block_inside S T hs ht hK sK tK
  let C := Uᗮ ⊓ K
  have hl : C < K := by
    apply lt_of_le_of_ne inf_le_right
    intro hz
    have hle : U ≤ Uᗮ := hUK.trans (hz ▸ (inf_le_left : C ≤ Uᗮ))
    exact hU (le_antisymm ((le_inf le_rfl hle).trans (le_of_eq U.inf_orthogonal_eq_bot)) bot_le)
  have hsc : Invariant S C := fun x hx => ⟨invariant_perp sH sU x hx.1,sK x hx.2⟩
  have htc : Invariant T C := fun x hx => ⟨invariant_perp tH tU x hx.1,tK x hx.2⟩
  obtain ⟨F,hF,hm,ho⟩ := jordan_blocks_in S T sH tH hs ht C hsc htc
  have hV (W : Submodule ℂ V) (hw : W ∈ F) : W ≤ Uᗮ := by
    have hh : W ≤ F.sup id := Finset.le_sup (f := id) hw
    rw [hF] at hh
    exact hh.trans inf_le_left
  refine ⟨insert U F,?_,?_,?_⟩
  · rw [Finset.sup_insert, hF]
    change U ⊔ (Uᗮ ⊓ K) = K
    rw [← sup_inf_assoc_of_le _ hUK, Submodule.sup_orthogonal_of_hasOrthogonalProjection, top_inf_eq]
  · intro W hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact ⟨hU,hd,sU,tU⟩
    · exact hm _ hw
  · intro W hw Z hz hne
    rcases Finset.mem_insert.mp hw with hw0 | hwF
    · subst W
      rcases Finset.mem_insert.mp hz with hz0 | hzF
      · exact (hne hz0.symm).elim
      · exact fun _ hu _ hz' => inner_eq_zero_symm.mp (hV _ hzF hz' _ hu)
    · rcases Finset.mem_insert.mp hz with hz0 | hzF
      · subst Z; exact hV _ hwF
      · exact ho _ hwF _ hzF hne
termination_by finrank ℂ K
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hl

#print axioms two_block_inside
#print axioms jordan_blocks_in
end QuantumPublicationMeasurement.Jordan
