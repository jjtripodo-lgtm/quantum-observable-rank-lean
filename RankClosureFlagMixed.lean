module
public import RankClosureFlagPerturbation
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-! The genuine mixed quantum/scalar obstruction. A vector at a different
tag cannot have all its output coordinates in a scalar tag's support. -/

namespace RankClosure
open Matrix LinearMap Module
open scoped Matrix ComplexOrder BigOperators

theorem sandwich_single_flag {ι n : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι→Type*} [∀ i,Fintype (r i)] (b : ι→ℕ)
    (K : ∀ t : FlagSlots b,Matrix (r t.1) n ℂ) (i : ι)
    (Z : Matrix (r i) (r i) ℂ) :
    (∑ t,(K t)ᴴ*((Pi.single i Z : ∀ k,Matrix (r k) (r k) ℂ) t.1)*K t) =
      ∑ t : Fin (b i),(K ⟨i,t⟩)ᴴ*Z*K ⟨i,t⟩ := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem conj_gram_outer {n o : Type*} [Fintype o] (A : Matrix o n ℂ) (v : o→ℂ) :
    Aᴴ*vecMulVec v (star v)*A = vecMulVec (Aᴴ*ᵥv) (star (Aᴴ*ᵥv)) := by
  rw [mul_vecMulVec,vecMulVec_mul,star_mulVec,conjTranspose_conjTranspose]

/-- The mixed rank constraint, proved by injecting the whole Kraus support of
i into bᵢ copies of the quotient by the scalar support j. -/
theorem flag_mixed_bound_of_product_injective {ι n : Type*} [Fintype ι] [Fintype n]
    {r : ι→Type*} [∀ i,Fintype (r i)] [∀ i,DecidableEq (r i)] (b : ι→ℕ)
    (K : ∀ t : FlagSlots b,Matrix (r t.1) n ℂ)
    (hin : Function.Injective (fun H : ∀ i,Matrix (r i) (r i) ℂ => ∑ t,(K t)ᴴ*H t.1*K t))
    (i j : ι) (hij : i≠j) (hj : b j=1) :
    Fintype.card (r i) + b i*Fintype.card (r j) ≤ b i*Fintype.card n := by
  classical
  letI : Unique (Fin (b j)) := (Fintype.card_eq_one_iff_nonempty_unique.mp (by simpa using hj)).some
  let J := K ⟨j,default⟩
  let T := Jᴴ.mulVecLin.range
  have hJJ : Function.Injective (fun Z : Matrix (r j) (r j) ℂ => Jᴴ*Z*J) := by
    intro Z W hh
    have h := hin (a₁:=Pi.single j Z) (a₂:=Pi.single j W) (by
      dsimp only
      rw [sandwich_single_flag,sandwich_single_flag,Fintype.sum_unique,Fintype.sum_unique]; exact hh)
    simpa using congrFun h j
  have hT : finrank ℂ T=Fintype.card (r j) := by
    change Jᴴ.rank=_
    rw [Matrix.rank_conjTranspose]
    have h := actual_rank_of_frame_right_inverse J (right_inverse_of_congruence_injective J hJJ)
    simpa only [Matrix.rank_conjTranspose_mul_self] using h
  let L : (r i→ℂ) →ₗ[ℂ] (Fin (b i) → ((n→ℂ)⧸T)) :=
    LinearMap.pi (fun t => T.mkQ.comp (K ⟨i,t⟩)ᴴ.mulVecLin)
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hs (t:Fin (b i)) : (K ⟨i,t⟩)ᴴ*ᵥv ∈ T :=
      (Submodule.Quotient.mk_eq_zero T).mp (congrFun hv t)
    choose a ha using hs
    let W := ∑ t : Fin (b i),vecMulVec (a t) (star (a t))
    have he : (∑ t : Fin (b i),(K ⟨i,t⟩)ᴴ * vecMulVec v (star v) *K ⟨i,t⟩) = Jᴴ*W*J := by
      simp only [W,Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [conj_gram_outer,conj_gram_outer]
      have hh : Jᴴ*ᵥa t=(K ⟨i,t⟩)ᴴ*ᵥv := ha t
      rw [hh]
    have eq := hin (a₁:=Pi.single i (vecMulVec v (star v))) (a₂:=Pi.single j W) (by
      dsimp only
      rw [sandwich_single_flag,sandwich_single_flag,Fintype.sum_unique (ι:=Fin (b j))]; exact he)
    have h0 : vecMulVec v (star v)=0 := by
      simpa only [Pi.single_eq_same,Pi.single_eq_of_ne hij] using congrFun eq i
    funext k
    have hh := congrArg (fun M : Matrix (r i) (r i) ℂ => M k k) h0
    simpa [vecMulVec,mul_eq_zero] using hh
  have h := LinearMap.finrank_le_finrank_of_injective hL
  have hq := T.finrank_quotient_add_finrank
  rw [hT,Module.finrank_pi] at hq
  have h' : Fintype.card (r i) ≤ b i*finrank ℂ ((n→ℂ) ⧸ T) := by
    simpa [Module.finrank_pi_fintype] using h
  calc
    _ ≤ b i * finrank ℂ ((n→ℂ) ⧸ T) + b i * Fintype.card (r j) := Nat.add_le_add_right h' _
    _ = _ := by rw [←Nat.mul_add,hq]

#print axioms sandwich_single_flag
#print axioms flag_mixed_bound_of_product_injective
end RankClosure
