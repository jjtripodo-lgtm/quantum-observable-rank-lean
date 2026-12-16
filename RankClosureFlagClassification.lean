module
public import RankClosureFlagMixed

@[expose] public section

/-! Numerical rank classification, in both directions, of actual PSD Choi
blocks of a finite quantum instrument with flagged heterogeneous outputs. -/

namespace RankClosure
open Matrix LinearMap Module
open scoped Matrix ComplexOrder BigOperators

theorem extreme_choi_rank_constraints {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (b : ι→ℕ) (E : ∀ i,Matrix (Fin (b i)×n) (Fin (b i)×n) ℂ)
    (he : E ∈ (choiSet b n).extremePoints ℝ) :
    Fintype.card n ≤ ∑ i,b i*(E i).rank ∧
    (∀ i j,i≠j → b j=1 → (E i).rank + b i*(E j).rank≤b i*Fintype.card n) ∧
    ∑ i,(E i).rank^2 ≤ (Fintype.card n)^2 := by
  classical
  have hbase := (mem_extremePoints_iff_left.mp he).1
  choose F hF hR using fun i => exists_minimal_gram (E i) (hbase.1 i)
  have heq : (fun i=>(F i)ᴴ*F i)=E := funext (fun i=>(hF i).symm)
  let K := slotFrame b F
  have hin := flag_product_injective_of_extreme b F hR (heq.symm ▸ he)
  refine ⟨?_,?_,?_⟩
  · let T := stackRows K
    have ht := traceOutput_tag_sandwich b K (fun i => (1 : Matrix (Fin (E i).rank) (Fin (E i).rank) ℂ))
    simp only [Matrix.mul_one] at ht
    have hg : Tᴴ*T=1 := calc
      _ = ∑ t,(K t)ᴴ*K t := stack_gram K
      _ = ∑ i,traceOutput ((F i)ᴴ*F i) := ht.symm
      _ = ∑ i,traceOutput (E i) := by simp_rw [← hF]
      _ = 1 := hbase.2
    have h1 := rank_mul_le_left Tᴴ T
    rw [hg,Matrix.rank_one] at h1
    refine le_trans h1 ?_
    rw [← sum_flag_slots b (fun i=>(E i).rank)]
    simpa only [Fintype.card_sigma,Fintype.card_fin] using (Tᴴ).rank_le_card_width
  · intro i j hij hj
    simpa only [Fintype.card_fin] using
      flag_mixed_bound_of_product_injective (r:=fun i=>Fin (E i).rank) b K hin i j hij hj
  · have hi := (flagSynthMat_injective_iff (r:=fun i=>Fin (E i).rank) b (fun t=>(K t)ᴴ) K).mpr hin
    have h := LinearMap.finrank_le_finrank_of_injective
      (f:=(flagSynthMat (r:=fun i=>Fin (E i).rank) b (fun t=>(K t)ᴴ) K).mulVecLin) hi
    simpa only [Module.finrank_pi,CoeffCells,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,pow_two] using h

/-- Full heterogeneous quantum-output criterion with the literal inequalities
of the manuscript: N≥d, S≤d², rᵢ≤bᵢ(d−rⱼ) only when i≠j and bⱼ=1. -/
theorem extreme_choi_rank_profile_iff {ι : Type*} [Fintype ι]
    (d : ℕ) (b r : ι→ℕ) (hd : 0<d) (hb : ∀ i,0<b i) :
    (∃ E : ∀ i,Matrix (Fin (b i)×Fin d) (Fin (b i)×Fin d) ℂ,
      E ∈ (choiSet b (Fin d)).extremePoints ℝ ∧ ∀ i,(E i).rank=r i) ↔
    d≤∑ i,b i*r i ∧ ∑ i,r i^2≤d^2 ∧
      ∀ i j,i≠j → b j=1 → r i≤b i*(d-r j) := by
  classical
  have small (hs : ∑ i,r i^2≤d^2) (i:ι) : r i≤d := by
    have h := Finset.single_le_sum (fun j _=>Nat.zero_le (r j^2)) (Finset.mem_univ i)
    nlinarith [le_trans h hs]
  constructor
  · rintro ⟨E,he,hE⟩
    obtain ⟨hn,hp,hg⟩ := extreme_choi_rank_constraints b E he
    simp only [Fintype.card_fin,hE] at hn hp hg
    refine ⟨hn,hg,?_⟩
    intro i j hij hj
    have hs := small hg j
    have h := hp i j hij hj
    rw [Nat.mul_sub]
    omega
  · rintro ⟨hn,hg,hp⟩
    apply admissible_profile_realizes_extreme_choi d b r hb hd hn _ hg
    intro i j hij hj
    have h := hp i j hij hj
    have hz := Nat.mul_le_mul_left (b i) (small hg j)
    rw [Nat.mul_sub] at h
    omega

#print axioms extreme_choi_rank_constraints
#print axioms extreme_choi_rank_profile_iff
end RankClosure
