import RankClosureCayleyBound
import RankClosureGaussianQ

/-! Exact normalized Gaussian-rational Kraus witnesses with an explicit bounded
Hermitian Cayley chart for every admissible complex instrument profile. -/
set_option warningAsError true
set_option maxHeartbeats 600000
namespace RankClosure.Grid
open Matrix Polynomial
open RankClosure.Univariate
open scoped BigOperators Matrix ComplexOrder

theorem normalized_stack_from_raw {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {b r : ι→ℕ} (K : ∀ t : FlagSlots b,Matrix (Fin (r t.1)) n ℂ)
    (hspan : Function.Injective (stackRows K).mulVec)
    (hi : Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ=>∑ t,(K t)ᴴ*H t.1*K t)) :
    ∃ W : Matrix (CayleyRow b r) n ℂ,Wᴴ*W=1 ∧ Function.Injective (stackSynth W).mulVec := by
  classical
  have hG := Matrix.PosDef.conjTranspose_mul_self (stackRows K) hspan
  rw [stack_gram] at hG
  obtain ⟨C,hC⟩ := exists_whitener _ hG
  let L (t : FlagSlots b) := K t*(C:Matrix n n ℂ)
  have hn : ∑ t,(L t)ᴴ*L t=1 := by
    simpa only [L,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc] using hC
  have hL : Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ=>∑ t,(L t)ᴴ*H t.1*L t) := by
    intro X Y h
    apply hi
    have hh : (C:Matrix n n ℂ)ᴴ*(∑ t,(K t)ᴴ*X t.1*K t)*(C:Matrix n n ℂ)=
        (C:Matrix n n ℂ)ᴴ*(∑ t,(K t)ᴴ*Y t.1*K t)*(C:Matrix n n ℂ) := by
      simpa only [L,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc] using h
    have h' := congrArg (fun M : Matrix n n ℂ =>
      ((C⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)ᴴ * M * ((C⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) hh
    have hl : ((C⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)ᴴ *
        (C:Matrix n n ℂ)ᴴ = 1 := by rw [← conjTranspose_mul]; simp
    simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul, Units.mul_inv_cancel_right] using h'
  exact ⟨stackRows L,(stack_gram L).trans hn,(flagSynthMat_injective_iff (r:=fun i=>Fin (r i)) b _ _).mpr hL⟩

/-- Every entry of the exactly normalized isometry has rational real and imaginary
parts. The coordinates of its skew-Hermitian Cayley parameter lie in
{0,...,2(Σ bᵢrᵢ)(Σ rᵢ²)}. This is not a condition number or runtime bound. -/
theorem bounded_cayley_rational_normalized_instrument {ι : Type*} [Fintype ι]
    (d : ℕ) (b r : ι→ℕ) (hd : 0<d) (hb : ∀ i,0<b i) (hn : d≤∑ i,b i*r i)
    (hs : ∑ i,r i^2≤d^2) (hm : ∀ i j,i≠j → b j=1 → r i≤b i*(d-r j)) :
    ∃ K : ∀ t : FlagSlots b,Matrix (Fin (r t.1)) (Fin d) ℂ,
      (∃ ord : LinearOrder (CayleyRow b r), ∃ e : Fin d ↪ CayleyRow b r,
        ∃ f : CayleyRow b r×CayleyRow b r→ℝ,
        (∀ z,∃ k : Fin (2*(∑ i,b i*r i)*(∑ i,r i^2)+1), f z=(k.val:ℝ)) ∧
        stackRows K= @cayleyStack _ _ _ ord.toDecidableEq (@skewReal _ ord f)
          (@coordinateStack _ _ ord.toDecidableEq e)) ∧
      (∀ t a j,∃ p q : ℚ,(K t a j).re=(p:ℝ) ∧ (K t a j).im=(q:ℝ)) ∧
      (∑ t,(K t)ᴴ*K t=1) ∧
      Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ=>∑ t,(K t)ᴴ*H t.1*K t) := by
  let E := CayleyRow b r
  letI ord : LinearOrder (CayleyRow b r) := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  letI : DecidableEq (CayleyRow b r) := ord.toDecidableEq
  have hcard : Fintype.card E=∑ i,b i*r i := by simp [E,CayleyRow,Fintype.card_sigma,Fintype.sum_sigma]
  have hc : Fintype.card (CoeffCells (fun i=>Fin (r i)))=∑ i,r i^2 := by
    simp [CoeffCells,Fintype.card_sigma,pow_two]
  obtain ⟨e⟩ : Nonempty (Fin d ↪ E) := Function.Embedding.nonempty_of_card_le (by simpa [hcard] using hn)
  let J := coordinateStack e
  have hJ := coordinateStack_isometry e
  obtain ⟨K,_,hK,hS⟩ := bounded_gaussian_integer_raw_instrument d b r hd hb hn hs hm
  obtain ⟨W,hW,hWS⟩ := normalized_stack_from_raw (b:=b) (r:=r) K hK hS
  obtain ⟨f,hf,hi⟩ := cayley_grid_from_isometry (b:=b) (r:=r) J W hJ hW hWS
  let V := cayleyStack (skewReal f) J
  refine ⟨unstack V,⟨inferInstance,e,f,?_,rfl⟩,?_,?_,?_⟩
  · have hh : Fintype.card (CayleyRow b r)=∑ i,b i*r i := hcard
    intro z
    obtain ⟨k,hk⟩:=hf z
    refine ⟨⟨k.val,?_⟩,hk⟩
    calc k.val < 2*Fintype.card (CayleyRow b r)*Fintype.card (CoeffCells (fun i=>Fin (r i)))+1 := k.isLt
         _ = _ := by rw [hh,hc]
  · have hh := skewReal_gaussianQ f (fun z=>by obtain ⟨k,hk⟩:=hf z; exact ⟨k.val,hk⟩)
    have hJ' (a:E) (j:Fin d) : J a j∈gaussianQ := by
      by_cases h : a=e j <;> simp [J,coordinateStack,h]
    intro t a j
    exact cayleyStack_mem_subfield gaussianQ (skewReal f) J (skewReal_skew f) hh hJ' ⟨t,a⟩ j
  · rw [←stack_gram]; exact cayleyStack_isometry _ (skewReal_skew _) _ hJ
  · exact (flagSynthMat_injective_iff (r:=fun i=>Fin (r i)) b _ _).mp hi

#print axioms normalized_stack_from_raw
#print axioms bounded_cayley_rational_normalized_instrument
end RankClosure.Grid
