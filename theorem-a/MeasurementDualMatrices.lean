import MeasurementConeSeparation
import MeasurementTraceDual
/-! Literal Hermitian price duality for any finite binary experiment. -/
open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.MatrixSeparator
open ConeSeparation TraceDual Transport
variable {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}
def signed {α : Type*} [Neg α] (b : Bool) (q : α) := if b then q else -q

theorem binary_hermitian {Q : Sq U} (h : binary Q) : Q.IsHermitian := by
  have hh := ((positive_iff_psd _).mp h.1).isHermitian.sub (isHermitian_one (n:=U) (α:=ℂ))
  simpa using hh

omit [Fintype U] [DecidableEq U] in
theorem single_moments (s : Fin k → Bool) (Q : Sq U) :
    moments (Pi.single s Q : Parents k U) = (Q,fun i => signed (s i) Q) := by
  classical
  apply Prod.ext
  · change ∑ z, (Pi.single s Q : Parents k U) z = Q
    simp [Pi.single_apply]
  · funext i
    change (∑ z, if z i then (Pi.single s Q : Parents k U) z else -((Pi.single s Q : Parents k U) z)) = _
    rw [Finset.sum_eq_single s]
    · simp [signed]
    · intro z _ hn
      rw [Pi.single_eq_of_ne hn]; simp
    · simp

/-- No SDP hypothesis and no invertibility assumption. This is exact
strong separation for the literal sign-parent feasibility problem. -/
theorem dual_matrices (A : Fin k → Sq U) (hA : ∀ i, (A i).IsHermitian)
    (hn : ¬compatible A) :
    ∃ (H₀ : Sq U) (H : Fin k → Sq U), H₀.IsHermitian ∧ (∀ i, (H i).IsHermitian) ∧
      (∀ s : Fin k → Bool, (H₀ + ∑ i, signed (s i) (H i)).PosSemidef) ∧
      pairing H₀ 1 + ∑ i, pairing (H i) (A i) < 0 := by
  classical
  obtain ⟨f,hnf,hpf⟩ := dual_separator A hn
  let g₀ := f.toLinearMap.comp (LinearMap.inl ℝ (Sq U) (Fin k → Sq U))
  let g (i : Fin k) := f.toLinearMap.comp ((LinearMap.inr ℝ (Sq U) (Fin k → Sq U)).comp
    (LinearMap.single ℝ (fun _ : Fin k => Sq U) i))
  have split (Q : Sq U) (V : Fin k → Sq U) :
      f (Q,V) = g₀ Q + ∑ i, g i (V i) := by
    have hs : ((Q,0) : Data k U) + ∑ i, (0,Pi.single i (V i)) = (Q,V) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum,LinearMap.sum_single_apply]
    rw [← hs,map_add,map_sum]
    rfl
  obtain ⟨H₀,hh₀,hg₀⟩ := hermitian_price g₀
  choose H hh hg using fun i => hermitian_price (g i)
  refine ⟨H₀,H,hh₀,hh,fun s => ?_,?_⟩
  · apply psd_of_pairing
    · apply hh₀.add
      change (∑ i, signed (s i) (H i))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases s i <;> simp [signed,(hh i).eq]
    · intro Q hQ
      have h := hpf (moments (Pi.single s Q)) ⟨_,?_,rfl⟩
      case refine_1 =>
        intro z
        by_cases e : z=s
        · simpa [e] using hQ.nonneg
        · simp [Pi.single_eq_of_ne e]
      rw [single_moments, split, hg₀ Q hQ.isHermitian] at h
      have e (i : Fin k) : g i (signed (s i) Q) = pairing (signed (s i) (H i)) Q := by
        cases s i <;> simp [signed,hg i Q hQ.isHermitian,pairing]
      simp_rw [e] at h
      simpa [pairing,Matrix.add_mul,Matrix.sum_mul,Matrix.trace_sum] using h
  · rwa [split, hg₀ 1 isHermitian_one, Finset.sum_congr rfl (fun i _ => hg i (A i) (hA i))] at hnf
#print axioms dual_matrices
end QuantumPublicationTargets.MatrixSeparator
