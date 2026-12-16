module
public import RankClosureArithmetic
public import RankClosureCounting
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-! Exact, single common-frame pushforwards for coefficient relations. -/

namespace RankClosure
open Module LinearMap Matrix
open scoped BigOperators Matrix

/-- Affine trivialization of every fiber over an arbitrary event. No choice or
independence of the left and right frame events is assumed. -/
noncomputable def preimageKerEquiv {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (f : X →ₗ[K] Y) (surj : Function.Surjective f)
    (P : Y → Prop) : {x : X // P (f x)} ≃ {y : Y // P y} × LinearMap.ker f where
  toFun x := ⟨⟨f x.1,x.2⟩,⟨x.1-surj.hasRightInverse.choose (f x.1), by
    change f (_-_) = 0
    rw [map_sub,surj.hasRightInverse.choose_spec _,sub_self]⟩⟩
  invFun x := ⟨x.2.1 + surj.hasRightInverse.choose x.1.1, by
    simpa only [map_add, LinearMap.mem_ker.mp x.2.2, zero_add, surj.hasRightInverse.choose_spec _]
      using x.1.2⟩
  left_inv x := by apply Subtype.ext; exact sub_add_cancel _ _
  right_inv x := by
    rcases x with ⟨⟨y,hy⟩,⟨k,hk⟩⟩
    have h : f (k + surj.hasRightInverse.choose y) = y := by
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add, surj.hasRightInverse.choose_spec _]
    apply Prod.ext
    · exact Subtype.ext h
    · apply Subtype.ext
      change k + _ - surj.hasRightInverse.choose (f _) = k
      rw [h, add_sub_cancel_right]

/-- Division-free uniform pushforward of arbitrary (possibly jointly defined)
events under a surjective linear map. -/
theorem card_preimage_uniform {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (f : X →ₗ[K] Y) (surj : Function.Surjective f)
    (P : Y → Prop) : Nat.card {x : X // P (f x)} * Nat.card Y =
      Nat.card {y : Y // P y} * Nat.card X := by
  have pre (Q : Y → Prop) := Nat.card_congr (preimageKerEquiv f surj Q)
  rw [pre, Nat.card_prod, Nat.mul_assoc, Nat.mul_comm _ (Nat.card Y)]
  congr 1
  have ht := pre (fun _ => True)
  have hx := Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : X => True.intro))
  have hy := Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : Y => True.intro))
  simpa only [Nat.card_prod, hx, hy] using ht.symm

/-- The one common rank-L factor sends unconstrained frame pairs onto *all*
pairs through its range. Thus a rank-stratified rectangular count transfers
to the event on the actual original coefficient map, not to surrogate frames. -/
noncomputable def factorRestriction {K U V D : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
    (T : U →ₗ[K] V) :
    ((V →ₗ[K] D) × (D →ₗ[K] U)) →ₗ[K]
      (((LinearMap.range T) →ₗ[K] D) × (D →ₗ[K] LinearMap.range T)) where
  toFun p := ⟨p.1.comp (LinearMap.range T).subtype,T.rangeRestrict.comp p.2⟩
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

theorem factorRestriction_surj {K U V D : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
    (T : U →ₗ[K] V) : Function.Surjective (factorRestriction (D:=D) T) := by
  obtain ⟨u,hu⟩ := (LinearMap.range T).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨v,hv⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr T.surjective_rangeRestrict)
  rintro ⟨a,b⟩
  refine ⟨⟨a.comp u,v.comp b⟩, Prod.ext ?_ ?_⟩
  · change (a.comp u).comp (LinearMap.range T).subtype = a
    rw [LinearMap.comp_assoc,hu,LinearMap.comp_id]
  · change T.rangeRestrict.comp (v.comp b) = b
    rw [← LinearMap.comp_assoc,hv,LinearMap.id_comp]


/-- Coordinate-free version of the actual finite-field rank stratum upper
bound, usable directly on the range of a coefficient map. -/
theorem card_rank_maps_le {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hq : 3 ≤ Fintype.card K) (k : ℕ) (hk : k ≤ finrank K V + finrank K W) :
    Nat.card {T : V →ₗ[K] W // finrank K T.range=k} ≤
      2*(Fintype.card K)^(k*(finrank K V+finrank K W-k)) := by
  let C := Nat.card {T : V →ₗ[K] W // finrank K T.range=k}
  let q := Fintype.card K
  have hmul := rank_factor_orbit_count (K:=K) (V:=V) (W:=W) k
  have hGL := half_full_gauge_group K hq k
  have hh : C*q^(k*k) ≤ (2*q^(k*(finrank K V+finrank K W-k)))*q^(k*k) := calc
    C*q^(k*k) ≤ C*(2*Nat.card (GL (Fin k) K)) := Nat.mul_le_mul_left C hGL
    _ = 2*(C*Nat.card (GL (Fin k) K)) := by ring
    _ ≤ 2*q^((finrank K V+finrank K W)*k) := Nat.mul_le_mul_left 2 hmul
    _ = _ := by
      rw [Nat.mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hk, Nat.mul_comm k]
  exact Nat.le_of_mul_le_mul_right hh (Nat.pow_pos (by dsimp [q]; omega))

theorem card_zero_comp_stratum {K E D : Type*} [Field K] [Fintype K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup D] [Module K D] [Module.Finite K D] (s : ℕ) :
    Nat.card {p : (E →ₗ[K] D) × (D →ₗ[K] E) // p.1.comp p.2=0 ∧ finrank K p.2.range=s} =
      Nat.card {v : D →ₗ[K] E // finrank K v.range=s} *
        Fintype.card K^((finrank K E-s)*finrank K D) := by
  classical
  let S := {v : D →ₗ[K] E // finrank K v.range=s}
  let F (v : S) := {u : E →ₗ[K] D // u.comp v.1=0}
  let e : {p : (E →ₗ[K] D) × (D →ₗ[K] E) // p.1.comp p.2=0 ∧ finrank K p.2.range=s} ≃ Sigma F := {
    toFun := fun x => ⟨⟨x.1.2,x.2.2⟩,⟨x.1.1,x.2.1⟩⟩
    invFun := fun z => ⟨⟨z.2.1,z.1.1⟩,z.2.2,z.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h (v : S) : Nat.card (F v) = Fintype.card K^((finrank K E-s)*finrank K D) := by
    simpa only [F,v.property] using (card_zero_comp (Y:=D) v.val)
  haveI : Finite D := Module.finite_of_finite K
  haveI : Finite E := Module.finite_of_finite K
  haveI : Finite (D →ₗ[K] E) := Module.finite_of_finite K
  haveI : Finite (E →ₗ[K] D) := Module.finite_of_finite K
  letI := Fintype.ofFinite S
  rw [Nat.card_congr e,Nat.card_sigma]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  rfl

/-- Zero-product probability stratum on maps between abstract vector spaces,
not merely on chosen coordinates. -/
theorem card_zero_comp_stratum_le {K E D : Type*} [Field K] [Fintype K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    (hq : 3 ≤ Fintype.card K) (s : ℕ) (hs : s ≤ finrank K E) :
    Nat.card {p : (E →ₗ[K] D) × (D →ₗ[K] E) // p.1.comp p.2=0 ∧ finrank K p.2.range=s} ≤
      2*Fintype.card K^(finrank K D * finrank K E + s*(finrank K E-s)) := by
  rw [card_zero_comp_stratum]
  have ht := Nat.mul_le_mul_right (Fintype.card K^((finrank K E-s)*finrank K D))
    (card_rank_maps_le (V:=D) (W:=E) hq s (by omega))
  suffices he : s*(finrank K D+finrank K E-s)+(finrank K E-s)*finrank K D =
      finrank K D *finrank K E+s*(finrank K E-s) by
    simpa only [Nat.mul_assoc, ← pow_add, he] using ht
  let d := finrank K D
  let L := finrank K E
  change s≤L at hs
  change s*(d+L-s)+(L-s)*d=d*L+s*(L-s)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hs
  rw [hz,Nat.add_comm d (s+z),Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring

/-- Literal stratum of frames satisfying X ∘ T ∘ Y = 0, with arbitrary fixed
coefficient map T. The rank statistic is the rank of Y projected through T.
Both frame choices are counted together. No projector independence assumption. -/
theorem card_fixed_relation_stratum_le {K U V D : Type*} [Field K] [Fintype K]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    (T : U →ₗ[K] V) (hq : 3 ≤ Fintype.card K) (s : ℕ) (hs : s≤finrank K T.range) :
    Nat.card {p : (V →ₗ[K] D) × (D →ₗ[K] U) //
      (p.1.comp T).comp p.2=0 ∧ finrank K (T.rangeRestrict.comp p.2).range=s} *
      (Fintype.card K)^(2*finrank K D*finrank K T.range) ≤
    2*(Fintype.card K)^(finrank K D*finrank K T.range + s*(finrank K T.range-s)) *
      Nat.card ((V →ₗ[K] D) × (D →ₗ[K] U)) := by
  let P := fun p : (T.range →ₗ[K] D) × (D →ₗ[K] T.range) =>
    p.1.comp p.2=0 ∧ finrank K p.2.range=s
  have ht := card_preimage_uniform (factorRestriction (D:=D) T) (factorRestriction_surj T) P
  have cc := card_zero_comp_stratum_le (E:=T.range) (D:=D) hq s hs
  have hh := ht.trans_le (Nat.mul_le_mul_right _ cc)
  have hd : Nat.card ((T.range →ₗ[K] D) × (D →ₗ[K] T.range)) =
      (Fintype.card K)^(2*finrank K D*finrank K T.range) := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K:=K) (V:=T.range →ₗ[K] D), Module.natCard_eq_pow_finrank (K:=K) (V:=D →ₗ[K] T.range),
      Module.finrank_linearMap,Module.finrank_linearMap,Nat.card_eq_fintype_card,← pow_add]
    congr 1; ring
  rw [hd] at hh
  exact hh


/-- The financial metaphor in the rank proof is made literal: every unit of
the admissible rank-stratum budget buys a factor of q in the full-frame
probability denominator. No profile, normalization, or limiting estimate is
baked into this general coefficient-map lemma. -/
theorem card_fixed_relation_budget {K U V D : Type*} [Field K] [Fintype K]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    (T : U →ₗ[K] V) (hq : 3 ≤ Fintype.card K) (σ : ℕ)
    (hbudget : ∀ s, s≤finrank K T.range → s≤finrank K D →
      σ+s*(finrank K T.range-s) ≤ finrank K D*finrank K T.range) :
    Nat.card {p : (V →ₗ[K] D) × (D →ₗ[K] U) // (p.1.comp T).comp p.2=0} *
      Fintype.card K ^ σ ≤
      2*(finrank K D+1)*Nat.card ((V →ₗ[K] D) × (D →ₗ[K] U)) := by
  classical
  let d := finrank K D
  let L := finrank K T.range
  let q := Fintype.card K
  let R := (V →ₗ[K] D) × (D →ₗ[K] U)
  let Z := {p : R // (p.1.comp T).comp p.2=0}
  let level (p : R) := finrank K (T.rangeRestrict.comp p.2).range
  have levD (p : R) : level p ≤ d := LinearMap.finrank_range_le _
  have levL (p : R) : level p ≤ L := Submodule.finrank_le _
  let S (s : Fin (d+1)) := {p : R // (p.1.comp T).comp p.2=0 ∧ level p=s.val}
  let e : Z ≃ Sigma S := {
    toFun := fun x => ⟨⟨level x.1, by have := levD x.1; omega⟩,⟨x.1,x.2,rfl⟩⟩
    invFun := fun x => ⟨x.2.1,x.2.2.1⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨s,hs⟩,⟨p,h,hp⟩⟩
      change level p = s at hp; subst s; rfl }
  haveI : Finite (V →ₗ[K] D) := Module.finite_of_finite K
  haveI : Finite (D →ₗ[K] U) := Module.finite_of_finite K
  have hlev (s : Fin (d+1)) : Nat.card (S s) * q^σ ≤ 2 * Nat.card R := by
    by_cases hs : s.val ≤ L
    · have b := hbudget s hs (by have := s.isLt; dsimp [d] at *; omega)
      change σ+s.val*(L-s.val)≤d*L at b
      have hw := card_fixed_relation_stratum_le (D:=D) T hq s hs
      change Nat.card (S s)*q^(2*d*L) ≤ 2*q^(d*L+s.val*(L-s.val))*Nat.card R at hw
      have hpow : q^(d*L+s.val*(L-s.val)+σ) ≤ q^(2*d*L) :=
        Nat.pow_le_pow_right (by dsimp [q]; omega) (by rw [Nat.mul_assoc]; omega)
      have hh : (Nat.card (S s)*q^σ)*q^(2*d*L) ≤ (2*Nat.card R)*q^(2*d*L) := calc
        _ = (Nat.card (S s)*q^(2*d*L))*q^σ := by ring
        _ ≤ (2*q^(d*L+s.val*(L-s.val))*Nat.card R)*q^σ := Nat.mul_le_mul_right _ hw
        _ = (2*Nat.card R)*q^(d*L+s.val*(L-s.val)+σ) := by rw [pow_add]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hpow
      exact Nat.le_of_mul_le_mul_right hh (Nat.pow_pos (by dsimp [q]; omega))
    · haveI : IsEmpty (S s) := ⟨fun x => hs (x.2.2 ▸ levL x.1)⟩
      simp
  change Nat.card Z*q^σ ≤ 2*(d+1)*Nat.card R
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_mul]
  exact (Finset.sum_le_sum (fun s _ => hlev s)).trans_eq (by simp; ring)


/-- The manuscript's mixed tag arithmetic implies the exact per-relation
probability saving for any concrete operator of the displayed rank. For a
POVM, take every b_i=1 and T to be the block diagonal coefficient relation. -/
theorem card_profile_relation {ι K U V D : Type*} [Field K] [Fintype K]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    (T : U →ₗ[K] V) (hq : 3 ≤ Fintype.card K) (S : Finset ι) (b r l : ι → ℕ)
    (hT : finrank K T.range=S.sum (fun i => b i*l i))
    (hd : 0<finrank K D) (hb : ∀ i∈S, 0<b i) (hr : ∀ i∈S, l i≤r i)
    (hpair : ∀ i∈S, ∀ j∈S, i≠j → b j=1 → r i+b i*r j≤b i*finrank K D)
    (hR : S.sum (fun i => r i^2)≤(finrank K D)^2)
    (hL : 0<S.sum (fun i => b i*l i))
    (hhalf : ∀ i∈S, 2*l i≤S.sum (fun j => b j*l j)) :
    Nat.card {p : (V →ₗ[K] D) × (D →ₗ[K] U) // (p.1.comp T).comp p.2=0} *
      Fintype.card K ^ S.sum (fun i => l i*(2*r i-l i)) ≤
      2*(finrank K D+1)*Nat.card ((V →ₗ[K] D) × (D →ₗ[K] U)) := by
  apply card_fixed_relation_budget T hq
  intro s hs hsd
  rw [hT] at hs ⊢
  let L := S.sum (fun i => b i*l i)
  have h := weighted_rank_stratum_nat S (finrank K D) s b r l hd hsd hb hpair hR hL hhalf
  have hsum : S.sum (fun i => l i*(2*r i-l i)) + S.sum (fun i => l i^2) =
      S.sum (fun i => 2*r i*l i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hl := hr i hi
    rw [sq, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
  have hp : s*(L-s)+s^2 = L*s := by
    change s≤L at hs
    rw [sq, ← Nat.mul_add, Nat.sub_add_cancel hs, Nat.mul_comm]
  change _ + L*s ≤ _*L+s^2+_ at h
  change _+s*(L-s) ≤ _*L
  omega

#print axioms preimageKerEquiv
#print axioms card_preimage_uniform
#print axioms factorRestriction
#print axioms factorRestriction_surj
#print axioms card_rank_maps_le
#print axioms card_zero_comp_stratum
#print axioms card_zero_comp_stratum_le
#print axioms card_fixed_relation_stratum_le
#print axioms card_fixed_relation_budget
#print axioms card_profile_relation
end RankClosure
