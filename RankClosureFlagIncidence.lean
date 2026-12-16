module
public import RankClosureSplitExistence

@[expose] public section

/-! Finite-field separation for actual repeated coefficient blocks in flagged
quantum outputs.  State space is the product over slots (i,t); the set of
relations is only over tags i, not independent variables for each t. -/

namespace RankClosure
open Module LinearMap Matrix
open scoped BigOperators Matrix
abbrev FlagSlots {ι : Type*} (b : ι→ℕ) := Σ i, Fin (b i)
abbrev SlotU {ι : Type*} {b : ι→ℕ} (U : ι→Type*) (t : FlagSlots b) := U t.1

theorem sum_flag_slots {ι : Type*} [Fintype ι] (b l : ι→ℕ) :
    (∑ t : FlagSlots b,l t.1) = ∑ i,b i*l i := by
  rw [Fintype.sum_sigma]
  simp

theorem card_flag_good_frames_fixed_nonzero {K ι D : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup D] [Module K D] [Module.Finite K D]
    (b : ι→ℕ) (hb : ∀ i,0<b i) (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (hq : 3 ≤ Fintype.card K) (hd : 0 < finrank K D)
    (hp : ∀ i j, i≠j → b j=1 → finrank K (U i)+b i*finrank K (U j)≤b i*finrank K D)
    (hg : ∑ i,(finrank K (U i))^2 ≤ (finrank K D)^2)
    (M : ∀ i,U i →ₗ[K] U i) (hM : M≠0) :
    Nat.card {p : (((t : FlagSlots b) → U t.1) →ₗ[K] D) × (D →ₗ[K] (t : FlagSlots b) → U t.1) //
      GoodBlockFrame (SlotU (b:=b) U) p ∧ (p.1.comp (LinearMap.piMap (fun t : FlagSlots b => M t.1))).comp p.2=0} *
      Fintype.card K^(∑ i,finrank K (M i).range*(2*finrank K (U i)-finrank K (M i).range)) ≤
      2*(finrank K D+1)*Nat.card ((((t : FlagSlots b) → U t.1) →ₗ[K] D) × (D →ₗ[K] (t : FlagSlots b) → U t.1)) := by
  classical
  let l i := finrank K (M i).range
  let Uall := (t : FlagSlots b) → U t.1
  let R := (Uall →ₗ[K] D) × (D →ₗ[K] Uall)
  let Bad := {p : R // GoodBlockFrame (SlotU (b:=b) U) p ∧ (p.1.comp (LinearMap.piMap (fun t : FlagSlots b => M t.1))).comp p.2=0}
  let Z := {p : R // (p.1.comp (LinearMap.piMap (fun t : FlagSlots b => M t.1))).comp p.2=0}
  haveI : Finite (Uall →ₗ[K] D) := Module.finite_of_finite K
  haveI : Finite (D →ₗ[K] Uall) := Module.finite_of_finite K
  by_cases hh : ∀ i,2*l i≤∑ j,b j*l j
  · have hz : 0 < ∑ j,b j*l j := by
      by_contra! h
      have hs := Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      apply hM; funext i
      apply LinearMap.range_eq_bot.mp
      apply Submodule.finrank_eq_zero.mp
      have h0 := hs i (Finset.mem_univ _)
      exact (Nat.mul_eq_zero.mp h0).resolve_left (hb i).ne'
    have hrang : finrank K (LinearMap.piMap (fun t : FlagSlots b => M t.1)).range=∑ i,b i*l i :=
      (finrank_piMap_range _).trans (sum_flag_slots b l)
    have ht := card_profile_relation (D:=D) (LinearMap.piMap (fun t : FlagSlots b => M t.1)) hq Finset.univ b
      (fun i => finrank K (U i)) l hrang hd (fun i _ => hb i) (fun i _ => (M i).finrank_range_le)
      (fun i _ j _ hij hhj => hp i j hij hhj) hg hz (fun i _ => hh i)
    have hin : Nat.card Bad ≤ Nat.card Z := Nat.card_le_card_of_injective
      (fun p : Bad => (⟨p.1,p.2.2⟩ : Z)) (fun _ _ h => Subtype.ext (congrArg (fun z : Z => z.val) h))
    exact (Nat.mul_le_mul_right _ hin).trans ht
  · haveI : IsEmpty Bad := ⟨fun p => hh (fun i => by
      have ht := relation_forces_half p.1.1 p.1.2 (fun t : FlagSlots b => M t.1)
        p.2.1.1 p.2.1.2 p.2.2 (⟨i,⟨0,hb i⟩⟩ : FlagSlots b)
      exact ht.trans_eq (sum_flag_slots b l))⟩
    change Nat.card Bad * _ ≤ _
    simp

theorem card_flag_good_frames_with_relation {K ι D : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup D] [Module K D] [Module.Finite K D]
    (b : ι→ℕ) (hb : ∀ i,0<b i) (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (hq : 3 ≤ Fintype.card K) (hd : 0 < finrank K D)
    (hp : ∀ i j, i≠j → b j=1 → finrank K (U i)+b i*finrank K (U j)≤b i*finrank K D)
    (hg : ∑ i,(finrank K (U i))^2 ≤ (finrank K D)^2) :
    Nat.card {p : (((t : FlagSlots b) → U t.1) →ₗ[K] D) × (D →ₗ[K] (t : FlagSlots b) → U t.1) //
      GoodBlockFrame (SlotU (b:=b) U) p ∧ ∃ M : ∀ i,U i →ₗ[K] U i, M≠0 ∧ (p.1.comp (LinearMap.piMap (fun t : FlagSlots b => M t.1))).comp p.2=0} *
      (Fintype.card K - 1) ≤
      (∏ i,(finrank K (U i)+1))*2^Fintype.card ι * (2*(finrank K D+1)) *
        Nat.card ((((t : FlagSlots b) → U t.1) →ₗ[K] D) × (D →ₗ[K] (t : FlagSlots b) → U t.1)) := by
  classical
  let q := Fintype.card K
  let r i := finrank K (U i)
  let I := (i : ι) → Fin (r i+1)
  let C := (i : ι) → U i →ₗ[K] U i
  let R := (((t : FlagSlots b) → U t.1) →ₗ[K] D) × (D →ₗ[K] (t : FlagSlots b) → U t.1)
  let Rel (p : R) (M : C) := (p.1.comp (LinearMap.piMap (fun t : FlagSlots b => M t.1))).comp p.2=0
  let Bad := {p : R // GoodBlockFrame (SlotU (b:=b) U) p ∧ ∃ M : C,M≠0 ∧ Rel p M}
  let ell (M : C) (i : ι) : Fin (r i+1) :=
    ⟨finrank K (M i).range, Nat.lt_succ_of_le (M i).finrank_range_le⟩
  let A (i : I) := {M : C // M≠0 ∧ ell M=i}
  let F (i : I) (M : A i) := {p : R // GoodBlockFrame (SlotU (b:=b) U) p ∧ Rel p M.1}
  let Q (l : I) := q^(∑ i,(l i).val*(2*r i-(l i).val))
  haveI (i : ι) : Finite (U i →ₗ[K] U i) := Module.finite_of_finite K
  haveI : Finite (((t : FlagSlots b) → U t.1) →ₗ[K] D) := Module.finite_of_finite K
  haveI : Finite (D →ₗ[K] (t : FlagSlots b) → U t.1) := Module.finite_of_finite K
  have hrank {l : I} (M : A l) (i : ι) : finrank K (M.1 i).range=(l i).val :=
    congrArg Fin.val (congrFun M.2.2 i)
  have hA (l : I) : Nat.card (A l) ≤ 2^Fintype.card ι * Q l := by
    let TT := {M : C // ∀ i,finrank K (M i).range=(l i).val}
    refine (Nat.card_le_card_of_injective (fun M : A l => (⟨M.1,hrank M⟩ : TT))
      (fun _ _ h => Subtype.ext (congrArg (fun z : TT => z.1) h))).trans ?_
    exact card_block_rank_profile_le U hq _ (fun i => Nat.le_of_lt_succ (l i).isLt)
  have hF (l : I) (M : A l) : Nat.card (F l M) * Q l ≤ 2*(finrank K D+1)*Nat.card R := by
    have hh := card_flag_good_frames_fixed_nonzero (D:=D) b hb U hq hd hp hg M.1 M.2.1
    simpa only [Q,← hrank M] using hh
  have hup := card_summed_strata A F Q _ _ (fun _ => Nat.pow_pos (by dsimp [q]; omega)) hA hF
  let chooseM (p : Bad) := p.2.2.choose
  have hw (p : Bad) : chooseM p≠0 ∧ Rel p.1 (chooseM p) := p.2.2.choose_spec
  have sm (p : R) (M : C) (c : K) (hh : Rel p M) : Rel p (c • M) := by
    have hs : LinearMap.piMap (fun t : FlagSlots b => (c • M) t.1) = c • LinearMap.piMap (fun t : FlagSlots b => M t.1) := by ext; rfl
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

theorem exists_flag_split_frames {K ι D : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup D] [Module K D] [Module.Finite K D]
    (b : ι→ℕ) (hb : ∀ i,0<b i) (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (hd : 0<finrank K D) (hr : ∀ i,finrank K (U i)≤finrank K D)
    (hp : ∀ i j, i≠j → b j=1 → finrank K (U i)+b i*finrank K (U j)≤b i*finrank K D)
    (hg : ∑ i,(finrank K (U i))^2 ≤ (finrank K D)^2)
    (hq : 3≤Fintype.card K)
    (hsize : 4^(Fintype.card (FlagSlots b))*((∏ i,(finrank K (U i)+1))*2^Fintype.card ι*
      (2*(finrank K D+1))) < Fintype.card K - 1) :
    ∃ x : ((t : FlagSlots b) → U t.1) →ₗ[K] D, ∃ y : D →ₗ[K] (t : FlagSlots b) → U t.1,
      GoodBlockFrame (SlotU (b:=b) U) (x,y) ∧ Function.Injective (fun M : ∀ i,U i →ₗ[K] U i =>
        (x.comp (LinearMap.piMap (fun t : FlagSlots b => M t.1))).comp y) := by
  classical
  let R := (((t : FlagSlots b) → U t.1) →ₗ[K] D) × (D →ₗ[K] (t : FlagSlots b) → U t.1)
  let C := (i : ι) → U i →ₗ[K] U i
  let f (p : R) (M : C) := (p.1.comp (LinearMap.piMap (fun t : FlagSlots b => M t.1))).comp p.2
  let Good := {p : R // GoodBlockFrame (SlotU (b:=b) U) p}
  let Bad := {p : R // GoodBlockFrame (SlotU (b:=b) U) p ∧ ∃ M : C, M≠0 ∧ f p M=0}
  haveI : Finite (((t : FlagSlots b) → U t.1) →ₗ[K] D) := Module.finite_of_finite K
  haveI : Finite (D →ₗ[K] (t : FlagSlots b) → U t.1) := Module.finite_of_finite K
  have allpos : 0<Nat.card R := Nat.card_pos
  have lower := card_good_frames_lower (D:=D) (SlotU (b:=b) U) hq (fun t => hr t.1)
  have upper := card_flag_good_frames_with_relation (D:=D) b hb U hq hd hp hg
  let a := 4^Fintype.card (FlagSlots b)
  let cb := (∏ i,(finrank K (U i)+1))*2^Fintype.card ι*(2*(finrank K D+1))
  let q := Fintype.card K
  change Nat.card R ≤ a*Nat.card Good at lower
  change Nat.card Bad*(q-1) ≤ cb*Nat.card R at upper
  change a*cb<q-1 at hsize
  have hno : ∃ p : Good,¬∃ M : C, M≠0 ∧ f p.1 M=0 := by
    by_contra! hh
    have e : Good ≃ Bad :=
      { toFun := fun p => ⟨p.1,p.2,hh p⟩
        invFun := fun p => ⟨p.1,p.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr e] at upper
    have : Nat.card R*(q-1) ≤ Nat.card R*(a*cb) := calc
      _ ≤ a*Nat.card Good*(q-1) := Nat.mul_le_mul_right _ lower
      _ = a*(Nat.card Good*(q-1)) := Nat.mul_assoc _ _ _
      _ ≤ a*(cb*Nat.card R) := Nat.mul_le_mul_left _ upper
      _ = _ := by ring
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hsize allpos)) this
  obtain ⟨p,hp0⟩ := hno
  refine ⟨p.1.1,p.1.2,p.2,?_⟩
  intro M N heq
  by_contra hMN
  apply hp0
  refine ⟨M-N, sub_ne_zero.mpr hMN, ?_⟩
  have hdiff : LinearMap.piMap (fun t : FlagSlots b => (M-N) t.1) = LinearMap.piMap (fun t : FlagSlots b => M t.1) - LinearMap.piMap (fun t : FlagSlots b => N t.1) := by ext; rfl
  dsimp only [f]
  dsimp only at heq
  rw [hdiff, LinearMap.comp_sub,LinearMap.sub_comp,heq,sub_self]


#print axioms sum_flag_slots
#print axioms card_flag_good_frames_fixed_nonzero
#print axioms card_flag_good_frames_with_relation
#print axioms exists_flag_split_frames
end RankClosure
