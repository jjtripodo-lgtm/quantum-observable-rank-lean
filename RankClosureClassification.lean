module
public import RankClosureRealization
public import RankClosurePerturbation

@[expose] public section

/-! Exact numerical classification of the ranks of finite-outcome extreme
complex POVMs, including zero effects. Not the quantum-instrument theorem. -/

namespace RankClosure
open Matrix LinearMap Module
open scoped Matrix ComplexOrder BigOperators

/-- The ranges of distinct outcome support frames have no common vector. A
common vector would realize the same nonzero outer product at both labels. -/
theorem disjoint_frame_ranges_of_product_injective {ι n : Type*} [Fintype ι] [Fintype n]
    {r : ι → Type*} [∀ i,Fintype (r i)] (K : ∀ i,Matrix (r i) n ℂ)
    (hin : Function.Injective (fun H : ∀ i, Matrix (r i) (r i) ℂ => ∑ i,(K i)ᴴ*H i*K i))
    (i j : ι) (hij : i≠j) :
    Disjoint (K i)ᴴ.mulVecLin.range (K j)ᴴ.mulVecLin.range := by
  classical
  have single_eq (t:ι) (M:Matrix (r t) (r t) ℂ) :
      ∑ k, (K k)ᴴ*((Pi.single t M : ∀ k,Matrix (r k) (r k) ℂ) k)*K k = (K t)ᴴ*M*K t := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne hj,Matrix.mul_zero,Matrix.zero_mul]
    · simp
  have outer (t:ι) (v:r t→ℂ) :
      (K t)ᴴ*vecMulVec v (star v)*K t = vecMulVec ((K t)ᴴ*ᵥv) (star ((K t)ᴴ*ᵥv)) := by
    rw [mul_vecMulVec,vecMulVec_mul,star_mulVec,conjTranspose_conjTranspose]
  apply Submodule.disjoint_def.mpr
  rintro x ⟨a,ha⟩ ⟨b,hb⟩
  change (K i)ᴴ*ᵥa=x at ha
  change (K j)ᴴ*ᵥb=x at hb
  have eq := hin (a₁:=Pi.single i (vecMulVec a (star a))) (a₂:=Pi.single j (vecMulVec b (star b))) (by
    dsimp only
    rw [single_eq,single_eq,outer,outer,ha,hb])
  have hmat : vecMulVec a (star a) = 0 := by
    simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hij] using congrFun eq i
  have haz : a=0 := by
    funext k
    have he := congrArg (fun M : Matrix (r i) (r i) ℂ => M k k) hmat
    simpa [vecMulVec,mul_eq_zero] using he
  rw [← ha,haz,mulVec_zero]

/-- Necessary numerical constraints for a physical extreme point, obtained
from its actual minimal Kraus frames (including rank-zero outcomes). -/
theorem extreme_povm_rank_constraints {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (E : ι → Matrix n n ℂ) (he : E ∈ (povmSet ι n).extremePoints ℝ) :
    Fintype.card n ≤ ∑ i,(E i).rank ∧
    (∀ i j,i≠j → (E i).rank+(E j).rank≤Fintype.card n) ∧
    ∑ i,(E i).rank^2≤(Fintype.card n)^2 := by
  classical
  have hp := (mem_extremePoints_iff_left.mp he).1
  choose K hK hR using fun i => exists_minimal_gram (E i) (hp.1 i)
  have hk : (fun i => (K i)ᴴ*K i) = E := funext (fun i => (hK i).symm)
  have hin := product_injective_of_extremal K hR (hk.symm ▸ he)
  have hr (i:ι) : (K i).rank=(E i).rank := by
    have hh := congrArg Matrix.rank (hK i)
    simpa only [rank_conjTranspose_mul_self] using hh.symm
  refine ⟨?_,?_,?_⟩
  · let T := stackRows K
    have hg : Tᴴ*T=1 := (stack_gram K).trans (by rw [show (∑ i, (K i)ᴴ*K i)=∑ i,E i by simp_rw [← hK]]; exact hp.2)
    have h1 := rank_mul_le_left Tᴴ T
    rw [hg, Matrix.rank_one] at h1
    exact le_trans h1 (by simpa only [Fintype.card_sigma,Fintype.card_fin] using (Tᴴ).rank_le_card_width)
  · intro i j hij
    have hd := disjoint_frame_ranges_of_product_injective K hin i j hij
    have h := Submodule.finrank_add_finrank_le_of_disjoint hd
    change (K i)ᴴ.rank+(K j)ᴴ.rank≤_ at h
    simpa only [rank_conjTranspose,hr,Module.finrank_pi] using h
  · have hi := (synthMat_injective_iff (fun i => (K i)ᴴ) K).mpr hin
    have h := LinearMap.finrank_le_finrank_of_injective (f:=(synthMat (fun i => (K i)ᴴ) K).mulVecLin) hi
    simpa only [Module.finrank_pi,CoeffCells,Fintype.card_sigma,Fintype.card_prod,
      Fintype.card_fin,pow_two] using h

/-- Exact if-and-only-if classification; no individual upper bound, auxiliary
matrices, right inverses, genericity or rank-stratum conditions are inputs. -/
theorem extreme_povm_rank_profile_iff {ι : Type*} [Fintype ι] (d : ℕ) (r : ι→ℕ) (hd : 0<d) :
    (∃ E : ι → Matrix (Fin d) (Fin d) ℂ,
       E ∈ (povmSet ι (Fin d)).extremePoints ℝ ∧ ∀ i,(E i).rank=r i) ↔
    d≤∑ i,r i ∧ (∀ i j,i≠j → r i+r j≤d) ∧ ∑ i,r i^2≤d^2 := by
  classical
  constructor
  · rintro ⟨E,he,hr⟩
    simpa only [hr,Fintype.card_fin] using extreme_povm_rank_constraints E he
  · rintro ⟨hfill,hp,hg⟩
    apply admissible_profile_realizes_extreme_povm d r hd _ hfill hp hg
    intro i
    have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (r j ^2)) (Finset.mem_univ i)
    nlinarith [le_trans hi hg]

#print axioms disjoint_frame_ranges_of_product_injective
#print axioms extreme_povm_rank_constraints
#print axioms extreme_povm_rank_profile_iff
end RankClosure
