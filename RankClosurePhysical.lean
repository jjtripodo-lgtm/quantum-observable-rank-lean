module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Actual complex-matrix half of the support-extremality criterion.
This file does not construct a raw frame from its numerical rank profile. -/



namespace RankClosure
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- A positive summand of a positive, nontrivial convex decomposition of a Gram
matrix annihilates every vector killed by its frame. -/
theorem decomposition_annihilates_frame_kernel {n r : Type*} [Fintype n] [Fintype r]
    (K : Matrix r n ℂ) (X Y : Matrix n n ℂ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hXY : a • X + b • Y = Kᴴ*K) {v : n → ℂ} (hv : K *ᵥ v = 0) :
    X *ᵥ v = 0 := by
  apply (hX.dotProduct_mulVec_zero_iff v).1
  have heq := congrArg (fun M : Matrix n n ℂ => star v ⬝ᵥ (M *ᵥ v)) hXY
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    ← mulVec_mulVec, hv, mulVec_zero, dotProduct_zero] at heq
  have h0 := (smul_nonneg ha.le (hX.dotProduct_mulVec_nonneg v))
  have h1 := (smul_nonneg hb.le (hY.dotProduct_mulVec_nonneg v))
  have hac : a • (star v ⬝ᵥ X *ᵥ v) = 0 :=
    le_antisymm (heq ▸ le_add_of_nonneg_right h1) h0
  exact (smul_eq_zero.mp hac).resolve_left ha.ne'

/-- A frame with a right inverse, and the physical support condition on a
Hermitian perturbation, produce its Hermitian coefficient block by literal
matrix operations. The right inverse need not be the Moore–Penrose inverse. -/
theorem supported_factorization {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (K : Matrix r n ℂ) (R : Matrix n r ℂ)
    (hKR : K*R=1) (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (hs : ∀ v, K *ᵥ v = 0 → X *ᵥ v = 0) :
    X = Kᴴ*(Rᴴ*X*R)*K := by
  have hright : X = X*(R*K) := by
    apply ext_iff_mulVec.mpr
    intro v
    have hz : K *ᵥ (v-(R*K)*ᵥv) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hKR, Matrix.one_mul, sub_self]
    have hx := hs _ hz
    rwa [mulVec_sub, sub_eq_zero, mulVec_mulVec] at hx
  have hleft := congrArg Matrix.conjTranspose hright
  simp only [hX.eq, conjTranspose_mul] at hleft
  calc
    X = (Kᴴ*Rᴴ)*X := hleft
    _ = (Kᴴ*Rᴴ)*(X*(R*K)) := congrArg (fun B => (Kᴴ*Rᴴ)*B) hright
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The actual convex set of all positive normalized effects with these outcome
labels, not the nonconvex stratum with prescribed ranks. -/
def povmSet (ι n : Type*) [Fintype ι] [Fintype n] [DecidableEq n] :
    Set (ι → Matrix n n ℂ) :=
  {P | (∀ i, (P i).PosSemidef) ∧ ∑ i, P i = 1}

/-- A normalized complex frame with independent within-tag products defines
an extreme point in the full real convex set of POVMs. -/
theorem extremal_of_product_injective {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {r : ι → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (K : ∀ i, Matrix (r i) n ℂ)
    (hR : ∀ i, ∃ R : Matrix n (r i) ℂ, K i * R = 1)
    (hn : ∑ i, (K i)ᴴ*K i = 1)
    (hi : Function.Injective (fun H : ∀ i, Matrix (r i) (r i) ℂ =>
        ∑ i, (K i)ᴴ*H i*K i)) :
    (fun i => (K i)ᴴ*K i) ∈ (povmSet ι n).extremePoints ℝ := by
  classical
  refine mem_extremePoints_iff_left.mpr ⟨⟨fun i => posSemidef_conjTranspose_mul_self _, hn⟩, ?_⟩
  intro X hX Y hY hseg
  obtain ⟨a,b,ha,hb,_,hab⟩ := hseg
  choose R hKR using hR
  have hfac (i : ι) : X i = (K i)ᴴ*((R i)ᴴ*X i*R i)*K i :=
    supported_factorization (K i) (R i) (hKR i) (X i) (hX.1 i).isHermitian
      (fun _ hv => decomposition_annihilates_frame_kernel (K i) (X i) (Y i)
        a b ha hb (hX.1 i) (hY.1 i) (congrFun hab i) hv)
  have hcoeff : (fun i => (R i)ᴴ*X i*R i) = (fun i => (1 : Matrix (r i) (r i) ℂ)) := by
    apply hi
    simp only [← hfac, Matrix.mul_one, hX.2, hn]
  funext i
  rw [hfac i, congrFun hcoeff i, Matrix.mul_one]

/-- The global product hypothesis already gives injectivity on each
coefficient block; since the block dimensions vary we use a dependent
singleton, not an embedding into anonymous equal-size blocks. -/
theorem injective_tag_congruence {ι n : Type*} [Fintype ι] [Fintype n]
    {r : ι → Type*} [∀ i, Fintype (r i)] (K : ∀ i, Matrix (r i) n ℂ)
    (hi : Function.Injective (fun H : ∀ i, Matrix (r i) (r i) ℂ =>
        ∑ i, (K i)ᴴ*H i*K i)) (j : ι) :
    Function.Injective (fun X : Matrix (r j) (r j) ℂ => (K j)ᴴ*X*K j) := by
  classical
  have hs (X : Matrix (r j) (r j) ℂ) :
      ∑ i, (K i)ᴴ*((Pi.single j X : ∀ t, Matrix (r t) (r t) ℂ) i)*K i = (K j)ᴴ*X*K j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, Matrix.mul_zero, Matrix.zero_mul]
    · simp
  intro X Y h
  have hxy : (Pi.single j X : ∀ i, Matrix (r i) (r i) ℂ) = Pi.single j Y := by
    apply hi
    simpa only [hs] using h
  simpa using congrFun hxy j

theorem right_inverse_of_congruence_injective {n r : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] (K : Matrix r n ℂ)
    (hi : Function.Injective (fun H : Matrix r r ℂ => Kᴴ*H*K)) :
    ∃ R : Matrix n r ℂ, K*R=1 := by
  have hz (v : r → ℂ) (hv : Kᴴ*ᵥv=0) : v=0 := by
    have hu : Kᴴ*(vecMulVec v (star v))*K=Kᴴ*(0 : Matrix r r ℂ)*K := by
      rw [mul_vecMulVec, hv]
      simp
    have hzero := hi hu
    funext i
    have h := congrArg (fun M : Matrix r r ℂ => M i i) hzero
    simpa [vecMulVec, mul_eq_zero] using h
  have hki : Function.Injective Kᴴ.mulVec := by
    intro v w heq
    apply sub_eq_zero.mp
    exact hz (v-w) (by rw [mulVec_sub, heq, sub_self])
  have hpos : (K*Kᴴ).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_self Kᴴ hki
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  exact ⟨Kᴴ*(K*Kᴴ)⁻¹, by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd]⟩

theorem actual_rank_of_frame_right_inverse {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (K : Matrix r n ℂ) (hR : ∃ R : Matrix n r ℂ, K * R = 1) :
    (Kᴴ*K).rank = Fintype.card r := by
  obtain ⟨R,hKR⟩ := hR
  rw [rank_conjTranspose_mul_self]
  refine le_antisymm (by simpa only [rank_conjTranspose] using Kᴴ.rank_le_card_width) ?_
  simpa only [hKR, rank_one] using rank_mul_le_left K R

/-- Product injectivity alone forces full row rank of each tag; no
right inverses or presumed physical perturbation theorem are input. -/
theorem normalized_extreme_and_ranks {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {r : ι → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (K : ∀ i, Matrix (r i) n ℂ) (hn : ∑ i, (K i)ᴴ*K i = 1)
    (hi : Function.Injective (fun H : ∀ i, Matrix (r i) (r i) ℂ =>
        ∑ i, (K i)ᴴ*H i*K i)) :
    (fun i => (K i)ᴴ*K i) ∈ (povmSet ι n).extremePoints ℝ ∧
      ∀ i, ((K i)ᴴ*K i).rank=Fintype.card (r i) := by
  have hR i := right_inverse_of_congruence_injective (K i) (injective_tag_congruence K hi i)
  exact ⟨extremal_of_product_injective K hR hn hi,
    fun i => actual_rank_of_frame_right_inverse (K i) (hR i)⟩

/-- Physical assembly of all Kraus rows; the tag dimension is allowed to vary. -/
def stackRows {ι n : Type*} {r : ι → Type*} (K : ∀ i, Matrix (r i) n ℂ) :
    Matrix (Sigma r) n ℂ := Matrix.of (fun ia x => K ia.1 ia.2 x)

theorem stack_gram {ι n : Type*} [Fintype ι]
    {r : ι → Type*} [∀ i, Fintype (r i)] (K : ∀ i, Matrix (r i) n ℂ) :
    (stackRows K)ᴴ * stackRows K = ∑ i, (K i)ᴴ*K i := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply,
    Fintype.sum_sigma, stackRows, Matrix.of_apply]

/-- An invertible change of basis whitens a positive definite complex matrix.
The chosen factor need not be the positive square root. -/
theorem exists_whitener {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (hG : G.PosDef) :
    ∃ C : (Matrix n n ℂ)ˣ, (C:Matrix n n ℂ)ᴴ*G*(C:Matrix n n ℂ)=1 := by
  open scoped MatrixOrder in
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
  have hB' : G=Bᴴ*B := hB
  have hg := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  rw [hB', Matrix.det_mul] at hg
  have hbdet : IsUnit B.det := isUnit_of_mul_isUnit_right hg
  obtain ⟨U,hU⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hbdet
  refine ⟨U⁻¹, ?_⟩
  rw [hB', ← hU]
  calc
    _ = ((U : Matrix n n ℂ)*((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))ᴴ *
        ((U : Matrix n n ℂ)*((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by simp

/-- Terminal witness bridge: a *raw*, not previously normalized, array
with a full column stack and injective product matrix gives an actual
normalized extreme complex POVM with the prescribed ranks. -/
theorem raw_frame_realizes_extreme {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {r : ι → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (K : ∀ i, Matrix (r i) n ℂ)
    (hspan : Function.Injective (stackRows K).mulVec)
    (hi : Function.Injective (fun H : ∀ i, Matrix (r i) (r i) ℂ =>
        ∑ i, (K i)ᴴ*H i*K i)) :
    ∃ C : (Matrix n n ℂ)ˣ,
      (fun i => (K i*(C : Matrix n n ℂ))ᴴ*(K i*(C : Matrix n n ℂ))) ∈ (povmSet ι n).extremePoints ℝ ∧
      ∀ i, ((K i*(C : Matrix n n ℂ))ᴴ*(K i*(C : Matrix n n ℂ))).rank=Fintype.card (r i) := by
  have hG := Matrix.PosDef.conjTranspose_mul_self (stackRows K) hspan
  rw [stack_gram] at hG
  obtain ⟨C,hC⟩ := exists_whitener _ hG
  refine ⟨C, normalized_extreme_and_ranks (fun i => K i * (C : Matrix n n ℂ)) ?_ ?_⟩
  · simpa only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc] using hC
  · intro X Y h
    apply hi
    have h' : (C:Matrix n n ℂ)ᴴ*(∑ i, (K i)ᴴ*X i*K i)*(C:Matrix n n ℂ) =
        (C:Matrix n n ℂ)ᴴ*(∑ i, (K i)ᴴ*Y i*K i)*(C:Matrix n n ℂ) := by
      simpa only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc] using h
    have h'' := congrArg (fun M : Matrix n n ℂ =>
      ((C⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)ᴴ * M * ((C⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) h'
    have hl : ((C⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)ᴴ *
        (C:Matrix n n ℂ)ᴴ = 1 := by rw [← conjTranspose_mul]; simp
    simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul, Units.mul_inv_cancel_right] using h''

/-- Coordinate projection onto the rows of one tag. -/
def coordinateRows {ι n : Type*} [DecidableEq n] (r : ι → Type*)
    (e : (Σ i, r i) ≃ n) (i : ι) : Matrix (r i) n ℂ :=
  Matrix.of fun a x => if e ⟨i,a⟩=x then 1 else 0

theorem coordinate_stack_injective {ι n : Type*} [Fintype n] [DecidableEq n]
    {r : ι → Type*} (e : (Σ i,r i) ≃ n) :
    Function.Injective (stackRows (coordinateRows r e)).mulVec := by
  intro x y h
  funext k
  obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective k
  have hh := congrFun h ⟨i,a⟩
  simpa [stackRows, coordinateRows, mulVec, dotProduct] using hh

theorem coordinate_products_injective {ι n : Type*} [Fintype ι] [DecidableEq n]
    {r : ι → Type*} [∀ i, Fintype (r i)] (e : (Σ i,r i) ≃ n) :
    Function.Injective (fun H : ∀ i, Matrix (r i) (r i) ℂ =>
        ∑ i, (coordinateRows r e i)ᴴ*H i*coordinateRows r e i) := by
  classical
  have readback (H : ∀ i, Matrix (r i) (r i) ℂ) (j : ι) (a b : r j) :
      (∑ i, (coordinateRows r e i)ᴴ*H i*coordinateRows r e i)
        (e ⟨j,a⟩) (e ⟨j,b⟩) = H j a b := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      coordinateRows, Matrix.of_apply, Equiv.apply_eq_iff_eq, apply_ite, mul_one, mul_zero, ite_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hn (c : r i) (t : r j) : (⟨i,c⟩ : Sigma r) ≠ ⟨j,t⟩ :=
        fun heq => hij (congrArg Sigma.fst heq)
      simp [hn]
    · simp
  intro X Y h
  funext i a b
  rw [← readback X i a b, ← readback Y i a b]
  exact congrArg (fun M : Matrix n n ℂ => M (e ⟨i,a⟩) (e ⟨i,b⟩)) h

/-- If the sum of the requested ranks equals the dimension, *every* profile
has a normalized extreme complex POVM witness of the exact ranks, without a
finite-field hypothesis. In particular this contains every admissible binary
profile, including either zero rank. This classical boundary is a regression
case for the general candidate, not a novelty claim. -/
theorem all_profiles_of_rank_sum_eq_dim {ι : Type*} [Fintype ι]
    (r : ι → ℕ) (d : ℕ) (ht : ∑ i, r i = d) :
    ∃ P ∈ (povmSet ι (Fin d)).extremePoints ℝ, ∀ i, (P i).rank=r i := by
  classical
  let e : (Σ i, Fin (r i)) ≃ Fin d := Fintype.equivOfCardEq
    (by simpa [Fintype.card_sigma] using ht)
  obtain ⟨C,hC,hR⟩ := raw_frame_realizes_extreme (coordinateRows (fun i => Fin (r i)) e)
      (coordinate_stack_injective e) (coordinate_products_injective e)
  exact ⟨_,hC,fun i => (hR i).trans (Fintype.card_fin _)⟩

#print axioms decomposition_annihilates_frame_kernel
#print axioms supported_factorization
#print axioms extremal_of_product_injective
#print axioms injective_tag_congruence
#print axioms right_inverse_of_congruence_injective
#print axioms actual_rank_of_frame_right_inverse
#print axioms normalized_extreme_and_ranks
#print axioms stack_gram
#print axioms exists_whitener
#print axioms raw_frame_realizes_extreme
#print axioms coordinate_stack_injective
#print axioms coordinate_products_injective
#print axioms all_profiles_of_rank_sum_eq_dim
end RankClosure
