import MeasurementIgnoreAncilla
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.SectorGeometry
open WhitenedBank ExposedCriterion SupportComplement MatrixSeparator
variable {V S:Type*} [Fintype V] [DecidableEq V] [Fintype S]
theorem sum_pd (P:S→Sq V) (hp:∀s,(P s).PosSemidef)
    (h : ∀ v:V→ℂ,(∀s,P s*ᵥv=0)→v=0) : (∑s,P s).PosDef := by
  have hn : (∑s,P s).PosSemidef := (Finset.sum_nonneg fun s _ => (hp s).nonneg).posSemidef
  apply hn.posDef_iff_isUnit.mpr
  apply mulVec_injective_iff_isUnit.mp
  apply (injective_iff_map_eq_zero (∑s,P s).mulVecLin).mpr
  intro v h0
  change (∑s,P s)*ᵥ v=0 at h0
  have dq := (hn.dotProduct_mulVec_zero_iff v).mpr h0
  have dd : ∑s,star v ⬝ᵥ (P s *ᵥ v)=0 := by
    simpa only [sum_mulVec,dotProduct_sum] using dq
  apply h v
  intro s
  apply ((hp s).dotProduct_mulVec_zero_iff v).mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun s _=>(hp s).dotProduct_mulVec_nonneg v)).mp dd s (Finset.mem_univ _)

theorem signed_sector_pd {k:ℕ} (hk:0<k) (P:(Fin k→Bool)→Sq V) (hp:∀s,(P s).PosSemidef)
    (h:∀i b (v:V→ℂ),(∀s,s i=b → P s*ᵥv=0)→v=0) :
    (∑s,P s).PosDef ∧ ∀i,((∑s,P s)+parentBank P i).PosDef ∧ ((∑s,P s)-parentBank P i).PosDef := by
  classical
  have sector (i:Fin k) (b:Bool) : (∑s,if s i=b then P s+P s else 0).PosDef := by
    apply sum_pd _ (fun s=>by split_ifs;exact (hp s).add (hp s);exact PosSemidef.zero)
    intro v hv
    apply h i b v
    intro s he
    have e:=hv s
    simp only [he,if_true,add_mulVec] at e
    funext j
    have vj:=congrFun e j
    change (P s*ᵥv) j+(P s*ᵥv) j=0 at vj
    change (P s*ᵥv) j=0
    linear_combination (1/2:ℂ)*vj
  constructor
  · exact sum_pd P hp (fun v hv=>h ⟨0,hk⟩ true v fun s _=>hv s)
  · intro i
    constructor
    · rw [parentBank,← Finset.sum_add_distrib]
      convert sector i true using 2 with s
      cases s i <;> simp [signed]
    · rw [parentBank,← Finset.sum_sub_distrib]
      convert sector i false using 2 with s
      cases s i <;> simp [signed]

#print axioms signed_sector_pd
end QuantumPublicationTargets.SectorGeometry
