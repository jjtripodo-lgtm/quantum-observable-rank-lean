import RankClosureRandomCertificate

/-! Numerically rescaling the whole Hermitian chart does not sacrifice the certified
success rate. The allowed grid is any finite set of distinct real scalars. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix MvPolynomial
open scoped BigOperators Matrix

noncomputable def badRealChart {ι n:Type*} [Fintype ι] {b r:ι→ℕ}
    [LinearOrder (CayleyRow b r)] {s:ℕ} (k:CayleyRow b r×CayleyRow b r→Fin s)
    (J:Matrix (CayleyRow b r) n ℂ) (T:Finset ℂ) : Finset (Fin s→ℂ) := by
  letI : DecidableEq (CayleyRow b r):=(inferInstance : LinearOrder (CayleyRow b r)).toDecidableEq
  classical
  exact (Fintype.piFinset (fun _:Fin s=>T)).filter (fun g=>
    ¬Function.Injective (stackSynth (cayleyStack (skewReal (fun z=>(g (k z)).re)) J)).mulVec)

theorem admissible_real_chart_failure {ι : Type*} [Fintype ι]
    (d:ℕ) (b r:ι→ℕ) [LinearOrder (CayleyRow b r)] (hd:0<d) (hb:∀ i,0<b i)
    (hn:d≤∑ i,b i*r i) (hs:∑ i,r i^2≤d^2) (hm:∀ i j,i≠j → b j=1 → r i≤b i*(d-r j))
    (e:Fin d ↪ CayleyRow b r) {s:ℕ} (k:CayleyRow b r×CayleyRow b r ≃ Fin s)
    (T:Finset ℂ) (hT:∀ z∈T,(z.re:ℂ)=z) :
    ((badRealChart k (coordinateStack e) T).card:ℚ≥0)/(T.card:ℚ≥0)^s ≤
    ((2*(∑ i,b i*r i)*(∑ i,r i^2):ℕ):ℚ≥0)/(T.card:ℚ≥0) := by
  letI : DecidableEq (CayleyRow b r):=(inferInstance : LinearOrder (CayleyRow b r)).toDecidableEq
  let N:=∑ i,b i*r i;let S:=∑ i,r i^2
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
  classical
  obtain ⟨P,hP,hdeg,hgood⟩:=cayley_rank_polynomial k J g hinit
  have hc : (badRealChart k J T).card ≤ ((Fintype.piFinset (fun _:Fin s=>T)).filter (fun u=>eval u P=0)).card := by
    apply Finset.card_le_card
    intro u hu
    obtain ⟨hv,hbad⟩:=Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hv,?_⟩
    by_contra h
    apply hbad
    apply hgood (fun j=>(u j).re)
    have he:(fun j=>(↑(u j).re:ℂ))=u:=by funext j;exact hT _ ((Fintype.mem_piFinset.mp hv) j)
    rwa [he]
  rw [hcard,hcs] at hdeg
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
    ((schwartz_zippel_totalDegree hP T).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdeg) (by positivity)))

#print axioms admissible_real_chart_failure
end RankClosure.Grid
