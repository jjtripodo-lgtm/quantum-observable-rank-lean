module
public import RankClosureIncidence

@[expose] public section

/-! Finite-field incidence for literal blocks, rather than assumed coefficient ranks. -/

namespace RankClosure
open Module LinearMap Matrix
open scoped BigOperators Matrix

/-- The range of a block operator is the full product of its actual ranges. -/
noncomputable def piMapRangeEquiv {K ι : Type*} [Field K]
    {U V : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (M : ∀ i,U i →ₗ[K] V i) :
    (LinearMap.piMap M).range ≃ₗ[K] (∀ i,(M i).range) where
  toFun x i := ⟨x.val i, by obtain ⟨u,hu⟩ := x.2; exact ⟨u i,congrFun hu i⟩⟩
  invFun x := ⟨fun i => (x i).val, by
    refine ⟨fun i => (x i).2.choose,funext (fun i => (x i).2.choose_spec)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_piMap_range {K ι : Type*} [Field K] [Fintype ι]
    {U V : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module.Finite K (V i)] (M : ∀ i,U i →ₗ[K] V i) :
    finrank K (LinearMap.piMap M).range = ∑ i, finrank K (M i).range :=
  (piMapRangeEquiv M).finrank_eq.trans (Module.finrank_pi_fintype K)

/-- A zero sum of operators forces each individual rank to be at most half
the sum of the ranks. The argument does not identify unrelated ranges. -/
theorem twice_rank_le_of_sum_zero {K ι D E : Type*} [Field K] [Fintype ι]
    [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E] [Module.Finite K E]
    (f : ι → D →ₗ[K] E) (hz : ∑ i, f i = 0) (j : ι) :
    2*finrank K (f j).range ≤ ∑ i,finrank K (f i).range := by
  classical
  have subadd (a c : D →ₗ[K] E) :
      finrank K (a+c).range ≤ finrank K a.range + finrank K c.range := by
    have h := Submodule.finrank_mono (LinearMap.range_add_le a c)
    have z := Submodule.finrank_sup_add_finrank_inf_eq a.range c.range
    omega
  have hs (s : Finset ι) :
      finrank K (∑ i∈s,f i).range ≤ ∑ i∈s,finrank K (f i).range := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Nat.le_zero]
      exact Submodule.finrank_eq_zero.mpr (LinearMap.range_eq_bot.mpr rfl)
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (subadd _ _).trans (Nat.add_le_add_left ih _)
  have hh := hs (Finset.univ.erase j)
  have hsplit := Finset.add_sum_erase (Finset.univ) f (Finset.mem_univ j)
  rw [hz] at hsplit
  have hrest := eq_neg_of_add_eq_zero_right hsplit
  rw [hrest, LinearMap.range_neg (f j)] at hh
  rw [← Finset.add_sum_erase Finset.univ (fun i => finrank K (f i).range) (Finset.mem_univ j)]
  simpa only [two_mul] using Nat.add_le_add_left hh (finrank K (f j).range)

/-- Unfolding unrestricted common frames gives an ordinary operator sum by
coordinate blocks. -/
theorem sum_sandwich_eq {K ι D : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup D] [Module K D]
    {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (x : (∀ i,U i) →ₗ[K] D) (y : D →ₗ[K] (∀ i,U i)) (M : ∀ i,U i →ₗ[K] U i) :
    (∑ i, ((x.comp (LinearMap.single K U i)).comp (M i)).comp ((LinearMap.proj i).comp y)) =
      (x.comp (LinearMap.piMap M)).comp y := by
  ext v
  simp only [LinearMap.sum_apply,LinearMap.comp_apply]
  rw [← map_sum]
  exact congrArg x (LinearMap.sum_single_apply U (LinearMap.piMap M (y v)))

/-- Full one-sided component ranks on a shared frame imply that a literal
coefficient relation can occur only in admissible (balanced) rank strata. -/
theorem relation_forces_half {K ι D : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    [∀ i, Module.Finite K (U i)]
    (x : (∀ i,U i) →ₗ[K] D) (y : D →ₗ[K] (∀ i,U i)) (M : ∀ i,U i →ₗ[K] U i)
    (hx : ∀ i, Function.Injective (x.comp (LinearMap.single K U i)))
    (hy : ∀ i, Function.Surjective ((LinearMap.proj i).comp y))
    (hz : (x.comp (LinearMap.piMap M)).comp y=0) (j : ι) :
    2*finrank K (M j).range ≤ ∑ i, finrank K (M i).range := by
  let a (i : ι) := x.comp (LinearMap.single K U i)
  let c (i : ι) := (LinearMap.proj i).comp y
  let f (i : ι) := ((a i).comp (M i)).comp (c i)
  have hr (i : ι) : finrank K (f i).range=finrank K (M i).range := by
    dsimp only [f]
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (hy i)),
      LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ (hx i) _).finrank_eq.symm
  have ht := twice_rank_le_of_sum_zero f ((sum_sandwich_eq x y M).trans hz) j
  simpa only [hr] using ht


/-- A good *single frame pair* has injective restrictions on the left and
surjective projections on the right, at every tag. -/
def GoodBlockFrame {K ι D : Type*} [Field K] [DecidableEq ι] [AddCommGroup D] [Module K D]
    (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (p : (((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i)) : Prop :=
    (∀ i, Function.Injective (p.1.comp (LinearMap.single K U i))) ∧
      (∀ i, Function.Surjective ((LinearMap.proj i).comp p.2))

/-- Every nonzero tuple of actual coefficient matrices gets its exact
codimension saving on the good common-frame locus; a purported relation with
one dominant component has *no* good frames, not merely low probability. -/
theorem card_good_frames_fixed_nonzero {K ι D : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup D] [Module K D] [Module.Finite K D]
    (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (hq : 3 ≤ Fintype.card K) (hd : 0 < finrank K D)
    (hp : ∀ i j, i≠j → finrank K (U i)+finrank K (U j)≤finrank K D)
    (hg : ∑ i,(finrank K (U i))^2 ≤ (finrank K D)^2)
    (M : ∀ i,U i →ₗ[K] U i) (hM : M≠0) :
    Nat.card {p : (((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i) //
      GoodBlockFrame U p ∧ (p.1.comp (LinearMap.piMap M)).comp p.2=0} *
      Fintype.card K^(∑ i,finrank K (M i).range*(2*finrank K (U i)-finrank K (M i).range)) ≤
      2*(finrank K D+1)*Nat.card ((((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i)) := by
  classical
  let l i := finrank K (M i).range
  let Uall := ∀ i,U i
  let R := (Uall →ₗ[K] D) × (D →ₗ[K] Uall)
  let Bad := {p : R // GoodBlockFrame U p ∧ (p.1.comp (LinearMap.piMap M)).comp p.2=0}
  let Z := {p : R // (p.1.comp (LinearMap.piMap M)).comp p.2=0}
  haveI : Finite (Uall →ₗ[K] D) := Module.finite_of_finite K
  haveI : Finite (D →ₗ[K] Uall) := Module.finite_of_finite K
  by_cases hh : ∀ i,2*l i≤∑ j,l j
  · have hz : 0 < ∑ j,l j := by
      by_contra! h
      have hs := Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      apply hM; funext i
      exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (hs i (Finset.mem_univ _)))
    have ht := card_profile_relation (D:=D) (LinearMap.piMap M) hq Finset.univ (fun _ => 1)
      (fun i => finrank K (U i)) l (by simpa only [one_mul] using finrank_piMap_range M)
      hd (by simp) (fun i _ => (M i).finrank_range_le)
      (fun i _ j _ hij _ => by simpa only [one_mul] using hp i j hij) hg
      (by simpa only [one_mul] using hz) (fun i _ => by simpa only [one_mul] using hh i)
    have hin : Nat.card Bad ≤ Nat.card Z := Nat.card_le_card_of_injective
      (fun p : Bad => (⟨p.1,p.2.2⟩ : Z)) (fun _ _ h => Subtype.ext (congrArg (fun z : Z => z.val) h))
    exact (Nat.mul_le_mul_right _ hin).trans ht
  · haveI : IsEmpty Bad := ⟨fun p => hh (relation_forces_half p.1.1 p.1.2 M p.2.1.1 p.2.1.2 p.2.2)⟩
    change Nat.card Bad * _ ≤ _
    simp

/-- Counts every actual tuple in a specified rank profile. Both the determinant
strata and their multiplicities are over the same field. -/
theorem card_block_rank_profile_le {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (hq : 3≤Fintype.card K) (l : ι → ℕ) (hl : ∀ i,l i≤finrank K (U i)) :
    Nat.card {M : ∀ i,U i →ₗ[K] U i // ∀ i,finrank K (M i).range=l i} ≤
      2^Fintype.card ι * (Fintype.card K)^(∑ i,l i*(2*finrank K (U i)-l i)) := by
  classical
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p:=fun i (M : U i →ₗ[K] U i) => finrank K M.range=l i)),
    Nat.card_pi]
  have h (i : ι) := card_rank_maps_le (V:=U i) (W:=U i) hq (l i) (by have := hl i; omega)
  refine (Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => h i)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ, Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [two_mul]


/-- Uniform double-counting with cost cancellation. An event of relative size
at most C/Q and at most B*Q possible labels costs at most BC, independently
at every profile. All inequalities are integer cross-multiplications. -/
theorem card_summed_strata {I : Type*} [Fintype I] (A : I → Type*) [∀ i, Finite (A i)]
    (F : ∀ i,A i → Type*) [∀ i a, Finite (F i a)] (Q : I → ℕ)
    (B C : ℕ) (hp : ∀ i,0<Q i)
    (hA : ∀ i, Nat.card (A i) ≤ B*Q i)
    (hF : ∀ i a, Nat.card (F i a) * Q i ≤ C) :
    Nat.card (Σ i, Σ a : A i, F i a) ≤ Fintype.card I * B*C := by
  classical
  letI (i : I) := Fintype.ofFinite (A i)
  have h (i : I) : Nat.card (Σ a : A i, F i a) ≤ B*C := by
    rw [Nat.card_sigma]
    have h1 : (∑ a, Nat.card (F i a))*Q i ≤ Nat.card (A i)*C := by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun a _ => hF i a).trans_eq (by simp [Nat.card_eq_fintype_card])
    apply Nat.le_of_mul_le_mul_right _ (hp i)
    exact (h1.trans (Nat.mul_le_mul_right C (hA i))).trans_eq (by ring)
  rw [Nat.card_sigma]
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp; ring)

/-- The common good frames with *any* nontrivial block relation obey the
projectivized union bound. The factor q−1 is actual distinct field multiples
of one chosen relation, not an unexplained projective parameter count. -/
theorem card_good_frames_with_relation {K ι D : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup D] [Module K D] [Module.Finite K D]
    (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (hq : 3 ≤ Fintype.card K) (hd : 0 < finrank K D)
    (hp : ∀ i j, i≠j → finrank K (U i)+finrank K (U j)≤finrank K D)
    (hg : ∑ i,(finrank K (U i))^2 ≤ (finrank K D)^2) :
    Nat.card {p : (((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i) //
      GoodBlockFrame U p ∧ ∃ M : ∀ i,U i →ₗ[K] U i, M≠0 ∧ (p.1.comp (LinearMap.piMap M)).comp p.2=0} *
      (Fintype.card K - 1) ≤
      (∏ i,(finrank K (U i)+1))*2^Fintype.card ι * (2*(finrank K D+1)) *
        Nat.card ((((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i)) := by
  classical
  let q := Fintype.card K
  let r i := finrank K (U i)
  let I := (i : ι) → Fin (r i+1)
  let C := (i : ι) → U i →ₗ[K] U i
  let R := (((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i)
  let Rel (p : R) (M : C) := (p.1.comp (LinearMap.piMap M)).comp p.2=0
  let Bad := {p : R // GoodBlockFrame U p ∧ ∃ M : C,M≠0 ∧ Rel p M}
  let ell (M : C) (i : ι) : Fin (r i+1) :=
    ⟨finrank K (M i).range, Nat.lt_succ_of_le (M i).finrank_range_le⟩
  let A (i : I) := {M : C // M≠0 ∧ ell M=i}
  let F (i : I) (M : A i) := {p : R // GoodBlockFrame U p ∧ Rel p M.1}
  let Q (l : I) := q^(∑ i,(l i).val*(2*r i-(l i).val))
  haveI (i : ι) : Finite (U i →ₗ[K] U i) := Module.finite_of_finite K
  haveI : Finite (((i : ι) → U i) →ₗ[K] D) := Module.finite_of_finite K
  haveI : Finite (D →ₗ[K] (i : ι) → U i) := Module.finite_of_finite K
  have hrank {l : I} (M : A l) (i : ι) : finrank K (M.1 i).range=(l i).val :=
    congrArg Fin.val (congrFun M.2.2 i)
  have hA (l : I) : Nat.card (A l) ≤ 2^Fintype.card ι * Q l := by
    let TT := {M : C // ∀ i,finrank K (M i).range=(l i).val}
    refine (Nat.card_le_card_of_injective (fun M : A l => (⟨M.1,hrank M⟩ : TT))
      (fun _ _ h => Subtype.ext (congrArg (fun z : TT => z.1) h))).trans ?_
    exact card_block_rank_profile_le U hq _ (fun i => Nat.le_of_lt_succ (l i).isLt)
  have hF (l : I) (M : A l) : Nat.card (F l M) * Q l ≤ 2*(finrank K D+1)*Nat.card R := by
    have hh := card_good_frames_fixed_nonzero (D:=D) U hq hd hp hg M.1 M.2.1
    simpa only [Q,← hrank M] using hh
  have hup := card_summed_strata A F Q _ _ (fun _ => Nat.pow_pos (by dsimp [q]; omega)) hA hF
  let chooseM (p : Bad) := p.2.2.choose
  have hw (p : Bad) : chooseM p≠0 ∧ Rel p.1 (chooseM p) := p.2.2.choose_spec
  have sm (p : R) (M : C) (c : K) (hh : Rel p M) : Rel p (c • M) := by
    have hs : LinearMap.piMap (c • M) = c • LinearMap.piMap M := by ext; rfl
    dsimp only [Rel] at hh ⊢
    rw [hs,LinearMap.comp_smul,LinearMap.smul_comp,hh,smul_zero]
  let ins (z : Bad × Kˣ) : Σ i, Σ M : A i, F i M :=
    let M : C := (z.2 : K) • chooseM z.1
    let ha : A (ell M) := ⟨M,smul_ne_zero z.2.ne_zero (hw z.1).1,rfl⟩
    ⟨ell M,ha,⟨z.1.1,z.1.2.1,sm _ _ _ (hw z.1).2⟩⟩
  have inj : Function.Injective ins := by
    rintro ⟨p,a⟩ ⟨u,b⟩ hh
    have he : p=u := Subtype.ext (congrArg (fun z : Σ i, Σ M : A i, F i M => z.2.2.1) hh)
    subst u
    have hM := congrArg (fun z : Σ i, Σ M : A i, F i M => z.2.1.1) hh
    have hcoeff : (a:K)=(b:K) := smul_left_injective K (hw p).1 hM
    rw [Units.ext hcoeff]
  have hlo := Nat.card_le_card_of_injective ins inj
  rw [Nat.card_prod,Nat.card_units,Nat.card_eq_fintype_card (α:=K)] at hlo
  have hi : Fintype.card I=∏ i,(r i+1) := by simp [I, Fintype.card_pi]
  rw [hi] at hup
  change Nat.card Bad*(q-1) ≤ _ 
  simpa only [Nat.mul_assoc, r, R] using hlo.trans hup

#print axioms piMapRangeEquiv
#print axioms finrank_piMap_range
#print axioms twice_rank_le_of_sum_zero
#print axioms sum_sandwich_eq
#print axioms relation_forces_half
#print axioms GoodBlockFrame
#print axioms card_good_frames_fixed_nonzero
#print axioms card_block_rank_profile_le
#print axioms card_summed_strata
#print axioms card_good_frames_with_relation
end RankClosure
