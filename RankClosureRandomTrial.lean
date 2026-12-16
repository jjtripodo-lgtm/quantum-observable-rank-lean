import RankClosureRandomTest
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! Explicit counting measure of physical failures on iid Cartesian-grid trials. -/
set_option warningAsError true
set_option maxHeartbeats 500000
namespace RankClosure.Grid
open Matrix MvPolynomial Finset Fintype
open scoped BigOperators Matrix

noncomputable def integerGrid (M:ℕ) : Finset ℂ := by
  classical exact (Finset.range (M+1)).image (fun k:ℕ=>(k:ℂ))

theorem integerGrid_card (M:ℕ) : (integerGrid M).card=M+1 := by
  classical
  simp [integerGrid,Finset.card_image_of_injective _ (Nat.cast_injective (R:=ℂ))]

theorem integerGrid_real {M:ℕ} {z:ℂ} (h:z∈integerGrid M) : (z.re:ℂ)=z := by
  classical
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp h
  simp

noncomputable def badCayleyGrid {ι n:Type*} [Fintype ι] {b r:ι→ℕ}
    [LinearOrder (CayleyRow b r)] {s:ℕ} (k:CayleyRow b r×CayleyRow b r→Fin s)
    (J:Matrix (CayleyRow b r) n ℂ) (M:ℕ) : Finset (Fin s→ℂ) := by
  letI : DecidableEq (CayleyRow b r):=(inferInstance : LinearOrder (CayleyRow b r)).toDecidableEq
  classical
  exact (Fintype.piFinset (fun _:Fin s=>integerGrid M)).filter (fun g=>
    ¬Function.Injective (stackSynth (cayleyStack (skewReal (fun z=>(g (k z)).re)) J)).mulVec)

theorem failing_grid_fraction {ι n:Type*} [Fintype ι] [Fintype n] [DecidableEq n] {b r:ι→ℕ}
    [LinearOrder (CayleyRow b r)] {s:ℕ} (k:CayleyRow b r×CayleyRow b r→Fin s)
    (J:Matrix (CayleyRow b r) n ℂ) (f₀:Fin s→ℝ)
    (h₀:Function.Injective (stackSynth (cayleyStack (skewReal (f₀∘k)) J)).mulVec) (M:ℕ) :
    ((badCayleyGrid k J M).card : ℚ≥0)/((M:ℚ≥0)+1)^s ≤
      ((2*Fintype.card (CayleyRow b r)*Fintype.card (CoeffCells (fun i=>Fin (r i))) : ℕ):ℚ≥0)/((M:ℚ≥0)+1) := by
  letI : DecidableEq (CayleyRow b r):=(inferInstance : LinearOrder (CayleyRow b r)).toDecidableEq
  classical
  obtain ⟨P,hP,hdeg,hgood⟩:=cayley_rank_polynomial k J f₀ h₀
  let S:=integerGrid M
  have hc : (badCayleyGrid k J M).card ≤ ((Fintype.piFinset (fun _:Fin s=>S)).filter (fun g=>eval g P=0)).card := by
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hv,hn⟩:=Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨hv,?_⟩
    by_contra hh
    apply hn
    apply hgood (fun j=>(g j).re)
    have he:(fun j=>(↑(g j).re:ℂ))=g := by
      funext j;exact integerGrid_real ((Fintype.mem_piFinset.mp hv) j)
    rwa [he]
  have hsz := schwartz_zippel_totalDegree hP S
  have hsize : (S.card:ℚ≥0)=M+1 := by rw [show S.card=M+1 from integerGrid_card M];simp
  rw [hsize] at hsz
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
    (hsz.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdeg) (by positivity)))

#print axioms failing_grid_fraction
end RankClosure.Grid
