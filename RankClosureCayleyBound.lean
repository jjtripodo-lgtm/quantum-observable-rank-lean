import RankClosureCayleySynthesis

/-! Exact finite Cayley grid for normalized physical Kraus frames. -/
set_option warningAsError true
set_option maxHeartbeats 350000
namespace RankClosure.Grid
open Matrix Polynomial
open RankClosure.Univariate
open scoped BigOperators Matrix

theorem cayley_grid_from_isometry {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {b r : ι→ℕ} [LinearOrder (CayleyRow b r)] (J W : Matrix (CayleyRow b r) n ℂ)
    (hJ : Jᴴ*J=1) (hW : Wᴴ*W=1) (hS : Function.Injective (stackSynth W).mulVec) :
    ∃ f : CayleyRow b r×CayleyRow b r→ℝ,
      (∀ z,∃ k : Fin ((2*Fintype.card (CayleyRow b r)) * Fintype.card (CoeffCells (fun i=>Fin (r i)))+1),f z=(k.val:ℝ)) ∧
      Function.Injective (stackSynth (cayleyStack (skewReal f) J)).mulVec := by
  letI : DecidableEq (CoeffCells (fun i=>Fin (r i))) := Classical.decEq _
  letI : DecidableEq (CayleyRow b r) := (inferInstance : LinearOrder (CayleyRow b r)).toDecidableEq
  let m := CayleyRow b r
  let B := 2*Fintype.card (CayleyRow b r) * Fintype.card (CoeffCells (fun i=>Fin (r i)))
  obtain ⟨p,D,hD,hCW⟩ := isometry_cayley_up_to_phase J W hJ hW
  obtain ⟨f₀,hf₀⟩ := skewReal_surjective D hD
  have hc : ratPhase p≠0 := fun h=>by have hz:=ratPhase_unit p; simp [h] at hz
  have hA : Function.Injective (stackSynth (cayleyNum (skewReal f₀) J)).mulVec := by
    rw [hf₀,cayleyNum_eq _ hD,hCW]
    exact (injective_synthesis_smul _ (skew_denom_unit _ hD).ne_zero).mpr
      ((injective_synthesis_smul _ hc).mpr hS)
  obtain ⟨L,hL⟩ := exists_left_test _ hA
  let good (f : CayleyRow b r×CayleyRow b r→ℝ) := (L*stackSynth (cayleyNum (skewReal f) J)).det≠0
  have h₀ : good f₀ := by simp [good,hL]
  have step (f : CayleyRow b r×CayleyRow b r→ℝ) (hf : good f) (z : CayleyRow b r×CayleyRow b r) :
      ∃ k : Fin (B+1),good (Function.update f z (k.val:ℝ)) := by
    let Wp : Matrix (CayleyRow b r) n (Polynomial ℂ) := cayleyNum (skewLine f z) (J.map C)
    let A := polyStackSynth (b:=b) (r:=r) Wp
    let P := ((L.map C)*A).det
    have ep (u:ℝ) : P.eval (u:ℂ)=(L*stackSynth (cayleyNum (skewReal (Function.update f z u)) J)).det := by
      change (Polynomial.evalRingHom (u:ℂ)) (((L.map C)*A).det)=_
      rw [RingHom.map_det]
      change (atComplex (u:ℂ) ((L.map C)*A)).det=_
      rw [atComplex_mul,evalCmat]
      dsimp only [A,Wp]
      rw [polyStackSynth_eval]; exact congrArg (fun T : Matrix (CayleyRow b r) n ℂ=> (L*stackSynth (b:=b) (r:=r) T).det) (cayleyNumLine_eval (m:=CayleyRow b r) J f z u)
    have hp : P≠0 := by
      intro h; apply hf
      have hh:=ep (f z); simpa [h] using hh.symm
    have hd : P.natDegree≤B := by
      have hh := degree_det_left_test A L (fun _=>2*Fintype.card m)
        (polyStackSynth_degree (b:=b) (r:=r) Wp (Fintype.card m) (cayleyNumLine_degree (m:=CayleyRow b r) J f z))
      change ((L.map C)*A).det.natDegree≤B
      simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm (Fintype.card (CoeffCells (fun i=>Fin (r i))))] using hh
    obtain ⟨k,hk⟩ := exists_small_nonroot P B hp hd
    refine ⟨k,?_⟩
    change (L*stackSynth (cayleyNum (skewReal (Function.update f z (k.val:ℝ))) J)).det≠0
    rw [←ep]; simpa only [Complex.ofReal_natCast] using hk
  obtain ⟨f,hf,hgrid⟩ := grid_all_coordinates (fun _=>B) good f₀ h₀ step
  have hinj := injective_of_det_left_test _ L hf
  rw [cayleyNum_eq _ (skewReal_skew f)] at hinj
  exact ⟨f,hgrid,(injective_synthesis_smul _ (skew_denom_unit _ (skewReal_skew f)).ne_zero).mp hinj⟩

#print axioms cayley_grid_from_isometry
end RankClosure.Grid
