module
public import RankClosureFlagRaw
public import RankClosurePerturbation

@[expose] public section

/-! The actual normalized PSD Choi slice, partial trace over *output*, and full
convex extremality for complex, heterogeneous finite quantum output spaces. -/

namespace RankClosure
open Matrix
open scoped Matrix ComplexOrder BigOperators

def traceOutput {R o n : Type*} [AddCommMonoid R] [Fintype o]
    (P : Matrix (o×n) (o×n) R) : Matrix n n R := fun x y => ∑ t,P (t,x) (t,y)

def choiSet {ι : Type*} [Fintype ι] (b : ι→ℕ) (n : Type*) [DecidableEq n] :
    Set (∀ i,Matrix (Fin (b i)×n) (Fin (b i)×n) ℂ) :=
  {P | (∀ i,(P i).PosSemidef) ∧ ∑ i,traceOutput (P i)=1}

def tagFrame {R ι n : Type*} {r : ι→Type*} (b : ι→ℕ)
    (K : ∀ t : FlagSlots b, Matrix (r t.1) n R) (i : ι) :
    Matrix (r i) (Fin (b i)×n) R := fun a tx => K ⟨i,tx.1⟩ a tx.2

/-- Partial-output trace of a supported Choi coefficient perturbation is the
sum of the same-coefficient Kraus products on its actual output indices. -/
theorem traceOutput_tag_sandwich {ι n : Type*} [Fintype ι]
    {r : ι→Type*} [∀ i,Fintype (r i)] (b : ι→ℕ)
    (K : ∀ t : FlagSlots b,Matrix (r t.1) n ℂ) (H : ∀ i,Matrix (r i) (r i) ℂ) :
    (∑ i,traceOutput ((tagFrame b K i)ᴴ*H i*tagFrame b K i)) =
      ∑ t,(K t)ᴴ*H t.1*K t := by
  ext x y
  simp only [Matrix.sum_apply,traceOutput,Matrix.mul_apply,Matrix.conjTranspose_apply,
    tagFrame,Fintype.sum_sigma]

theorem tag_congruence_injective_of_flag {ι n : Type*} [Fintype ι] [Fintype n]
    {r : ι→Type*} [∀ i,Fintype (r i)] (b : ι→ℕ)
    (K : ∀ t : FlagSlots b,Matrix (r t.1) n ℂ)
    (hi : Function.Injective (fun H : ∀ i,Matrix (r i) (r i) ℂ => ∑ t,(K t)ᴴ*H t.1*K t))
    (j : ι) : Function.Injective (fun M : Matrix (r j) (r j) ℂ =>
      (tagFrame b K j)ᴴ*M*tagFrame b K j) := by
  classical
  have hbig : Function.Injective (fun H : ∀ i,Matrix (r i) (r i) ℂ =>
      fun i => (tagFrame b K i)ᴴ*H i*tagFrame b K i) := by
    intro X Y h
    apply hi
    dsimp only
    rw [← traceOutput_tag_sandwich b K X, ← traceOutput_tag_sandwich b K Y]
    exact Finset.sum_congr rfl (fun i _ => congrArg traceOutput (congrFun h i))
  intro X Y hh
  have h := hbig (a₁:=Pi.single j X) (a₂:=Pi.single j Y) (by
    funext i
    by_cases hij : i=j
    · subst i; simpa using hh
    · simp [Pi.single_eq_of_ne hij])
  simpa using congrFun h j

/-- Product independence of a normalized Kraus frame certifies an extreme
point of the entire normalized PSD Choi slice and its actual Choi ranks. -/
theorem extreme_choi_of_normalized_frame {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {r : ι→Type*} [∀ i,Fintype (r i)] [∀ i,DecidableEq (r i)] (b : ι→ℕ)
    (K : ∀ t : FlagSlots b,Matrix (r t.1) n ℂ) (hn : ∑ t,(K t)ᴴ*K t=1)
    (hi : Function.Injective (fun H : ∀ i,Matrix (r i) (r i) ℂ => ∑ t,(K t)ᴴ*H t.1*K t)) :
    (fun i=>(tagFrame b K i)ᴴ*tagFrame b K i) ∈ (choiSet b n).extremePoints ℝ ∧
      ∀ i,((tagFrame b K i)ᴴ*tagFrame b K i).rank=Fintype.card (r i) := by
  classical
  let F := tagFrame b K
  have hR (i:ι) := right_inverse_of_congruence_injective (F i) (tag_congruence_injective_of_flag b K hi i)
  refine ⟨?_,fun i => actual_rank_of_frame_right_inverse (F i) (hR i)⟩
  have hbase : ∑ i,traceOutput ((F i)ᴴ*F i) = 1 := by
    have h := traceOutput_tag_sandwich b K (fun i=> (1 : Matrix (r i) (r i) ℂ))
    simpa only [Matrix.mul_one,hn] using h
  refine mem_extremePoints_iff_left.mpr ⟨⟨fun i => posSemidef_conjTranspose_mul_self _, hbase⟩,?_⟩
  intro X hX Y hY hseg
  obtain ⟨a,c,ha,hc,_,hac⟩ := hseg
  choose R hKR using hR
  let Z i := (R i)ᴴ*X i*R i
  have hfac (i:ι) : X i=(F i)ᴴ*Z i*F i :=
    supported_factorization (F i) (R i) (hKR i) (X i) (hX.1 i).isHermitian
      (fun _ hv => decomposition_annihilates_frame_kernel (F i) (X i) (Y i)
        a c ha hc (hX.1 i) (hY.1 i) (congrFun hac i) hv)
  have hcoeff : Z=(fun i => (1 : Matrix (r i) (r i) ℂ)) := by
    apply hi
    dsimp only
    rw [← traceOutput_tag_sandwich b K Z,← traceOutput_tag_sandwich b K (fun i => (1 : Matrix (r i) (r i) ℂ))]
    change (∑ i,traceOutput ((F i)ᴴ*Z i*F i)) = _
    simp only [← hfac,Matrix.mul_one,hX.2]
    exact hbase.symm
  funext i
  rw [hfac,congrFun hcoeff i,Matrix.mul_one]

theorem raw_flag_frame_realizes_extreme_choi {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {r : ι→Type*} [∀ i,Fintype (r i)] [∀ i,DecidableEq (r i)] (b : ι→ℕ)
    (K : ∀ t : FlagSlots b,Matrix (r t.1) n ℂ) (hspan : Function.Injective (stackRows K).mulVec)
    (hi : Function.Injective (fun H : ∀ i,Matrix (r i) (r i) ℂ => ∑ t,(K t)ᴴ*H t.1*K t)) :
    ∃ E : ∀ i,Matrix (Fin (b i)×n) (Fin (b i)×n) ℂ,
      E ∈ (choiSet b n).extremePoints ℝ ∧ ∀ i,(E i).rank=Fintype.card (r i) := by
  classical
  have hG := Matrix.PosDef.conjTranspose_mul_self (stackRows K) hspan
  rw [stack_gram] at hG
  obtain ⟨C,hC⟩ := exists_whitener _ hG
  let L (t : FlagSlots b) := K t*(C:Matrix n n ℂ)
  have hn : ∑ t,(L t)ᴴ*L t=1 := by
    simpa only [L,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc] using hC
  have hL : Function.Injective (fun H : ∀ i,Matrix (r i) (r i) ℂ => ∑ t,(L t)ᴴ*H t.1*L t) := by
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
  exact ⟨_,extreme_choi_of_normalized_frame b L hn hL⟩

/-- Sufficiency for the full flagged complex Choi slice. No generalized
apparatus is reduced to scalar-output POVMs. The coefficients are coupled
across every quantum output of a tag. -/
theorem admissible_profile_realizes_extreme_choi {ι : Type*} [Fintype ι]
    (d : ℕ) (b r : ι→ℕ) (hb : ∀ i,0<b i) (hd : 0<d)
    (hfill : d≤∑ i,b i*r i) (hp : ∀ i j,i≠j → b j=1 → r i+b i*r j≤b i*d)
    (hg : ∑ i,r i^2≤d^2) :
    ∃ E : ∀ i,Matrix (Fin (b i)×Fin d) (Fin (b i)×Fin d) ℂ,
      E ∈ (choiSet b (Fin d)).extremePoints ℝ ∧ ∀ i,(E i).rank=r i := by
  classical
  have hr (i : ι) : r i≤d := by
    have h := Finset.single_le_sum (fun j _=>Nat.zero_le (r j^2)) (Finset.mem_univ i)
    nlinarith [le_trans h hg]
  obtain ⟨K,hs,hi⟩ := exists_flag_physical_raw_frame d b r hb hd hr hfill hp hg
  obtain ⟨E,he,hE⟩ := raw_flag_frame_realizes_extreme_choi (r:=fun i=>Fin (r i)) b K hs hi
  exact ⟨E,he,fun i=>(hE i).trans (Fintype.card_fin _)⟩

#print axioms traceOutput_tag_sandwich
#print axioms tag_congruence_injective_of_flag
#print axioms extreme_choi_of_normalized_frame
#print axioms raw_flag_frame_realizes_extreme_choi
#print axioms admissible_profile_realizes_extreme_choi
end RankClosure
