import RankClosureRandomTrial
import RankClosureRational

/-! Fewer than half the integer Cayley grid points fail for **every** admissible
numerical profile, any coordinate isometry, and any enumeration of variables.
Isometry is automatic at every point; a trial fails precisely on deficient
physical product synthesis, not because of one arbitrarily fixed determinant. -/
set_option warningAsError true
set_option maxHeartbeats 600000
namespace RankClosure.Grid
open Matrix
open scoped BigOperators Matrix

theorem admissible_instrument_random_failure_lt_half {ι : Type*} [Fintype ι]
    (d:ℕ) (b r:ι→ℕ) [LinearOrder (CayleyRow b r)] (hd:0<d) (hb:∀ i,0<b i)
    (hn:d≤∑ i,b i*r i) (hs:∑ i,r i^2≤d^2) (hm:∀ i j, i≠j→ b j=1→ r i≤b i*(d-r j))
    (e:Fin d ↪ CayleyRow b r) {s:ℕ} (k:CayleyRow b r×CayleyRow b r ≃ Fin s) :
    let N:=∑ i,b i*r i
    let S:=∑ i,r i^2
    let M:=4*N*S
    let F:=((badCayleyGrid k (coordinateStack e) M).card:ℚ≥0)/((M:ℚ≥0)+1)^s
    F≤((2*N*S:ℕ):ℚ≥0)/((M:ℚ≥0)+1) ∧ F<1/2 := by
  letI : DecidableEq (CayleyRow b r):=(inferInstance : LinearOrder (CayleyRow b r)).toDecidableEq
  let N:=∑ i,b i*r i;let S:=∑ i,r i^2
  let M:=4*N*S
  let J:=coordinateStack e
  have hJ:=coordinateStack_isometry e
  have hcard : Fintype.card (CayleyRow b r)=N := by simp [N,CayleyRow,Fintype.card_sigma,Fintype.sum_sigma]
  have hcs : Fintype.card (CoeffCells (fun i=>Fin (r i)))=S := by simp [S,CoeffCells,Fintype.card_sigma,pow_two]
  obtain ⟨K,_,hK,hS⟩:=bounded_gaussian_integer_raw_instrument d b r hd hb hn hs hm
  obtain ⟨W,hW,hWS⟩:=normalized_stack_from_raw (b:=b) (r:=r) K hK hS
  obtain ⟨p,D,hD,hCW⟩:=isometry_cayley_up_to_phase J W hJ hW
  obtain ⟨f,hf⟩:=skewReal_surjective D hD
  have hphase:ratPhase p≠0:=fun h=>by have hh:=ratPhase_unit p;simp [h] at hh
  let g:Fin s→ℝ:=f∘k.symm
  have hg:g∘k=f:=by funext x;simp [g]
  have hinit:Function.Injective (stackSynth (cayleyStack (skewReal (g∘k)) J)).mulVec:=by
    rw [hg,hf,hCW];exact (injective_synthesis_smul _ hphase).mpr hWS
  have ht:=failing_grid_fraction k J g hinit M
  rw [hcard,hcs] at ht
  refine ⟨ht,ht.trans_lt ?_⟩
  change (((2*N*S:ℕ):ℚ≥0)/(((4*N*S:ℕ):ℚ≥0)+1))<1/2
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast
  ring_nf
  simp

#print axioms admissible_instrument_random_failure_lt_half
end RankClosure.Grid
