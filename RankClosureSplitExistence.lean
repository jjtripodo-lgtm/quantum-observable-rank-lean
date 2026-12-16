module
public import RankClosureBlockIncidence

@[expose] public section

/-! Actual finite-field simultaneous frame existence, using a projectivized
global count rather than a hypothesis that the desired frames exist. -/

namespace RankClosure
open Module LinearMap Matrix
open scoped BigOperators Matrix

/-- Function-level parameterization of a full collection of automorphisms by
the ordinary finite matrix group, after a single finite-dimensional basis choice. -/
noncomputable def coordAut {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    [Module.Finite K D] (g : GL (Fin (finrank K D)) K) : D ≃ₗ[K] D :=
  let d := finrank K D
  let E : (Fin d → K) ≃ₗ[K] D := LinearEquiv.ofFinrankEq _ _ (by simp [d])
  let G := (Matrix.GeneralLinearGroup.toLin (n:=Fin d) (R:=K)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin d → K))
  E.symm.trans ((G g).trans E)

theorem coordAut_injective {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    [Module.Finite K D] : Function.Injective (fun g : GL (Fin (finrank K D)) K =>
      (coordAut g : D →ₗ[K] D)) := by
  let d := finrank K D
  let E : (Fin d → K) ≃ₗ[K] D := LinearEquiv.ofFinrankEq _ _ (by simp [d])
  let G := (Matrix.GeneralLinearGroup.toLin (n:=Fin d) (R:=K)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin d → K))
  intro g h hh
  apply G.injective
  apply LinearEquiv.toLinearMap_injective
  apply (E.arrowCongr E).injective
  exact hh

/-- If a surjective linear pushforward of square matrices has some property on
every invertible input, at least half of the outputs have the property, uniformly
in both dimensions for fields of size at least three. -/
theorem half_inputs_from_aut {K D X : Type*} [Field K] [Fintype K]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    [AddCommGroup X] [Module K X] [Module.Finite K X]
    (hq : 3 ≤ Fintype.card K) (F : (D →ₗ[K] D) →ₗ[K] X) (hF : Function.Surjective F)
    (P : X → Prop) (hG : ∀ g : D ≃ₗ[K] D, P (F g.toLinearMap)) :
    Nat.card X ≤ 2*Nat.card {x : X // P x} := by
  classical
  let E := D →ₗ[K] D
  let Ev := {x : E // P (F x)}
  letI : Finite E := Module.finite_of_finite K
  have hGcount : Nat.card (GL (Fin (finrank K D)) K) ≤ Nat.card Ev :=
    Nat.card_le_card_of_injective (fun g => (⟨coordAut g,hG _⟩ : Ev))
      (fun _ _ h => coordAut_injective (congrArg (fun z : Ev => z.val) h))
  have he : Nat.card E ≤ 2*Nat.card Ev := calc
    Nat.card E = (Fintype.card K)^(finrank K D*finrank K D) := by
      rw [Module.natCard_eq_pow_finrank (K:=K), Nat.card_eq_fintype_card, Module.finrank_linearMap]
    _ ≤ 2*Nat.card (GL (Fin (finrank K D)) K) := half_full_gauge_group K hq _
    _ ≤ _ := Nat.mul_le_mul_left _ hGcount
  have hpr := card_preimage_uniform F hF P
  have hE : 0<Nat.card E := Nat.card_pos
  apply Nat.le_of_mul_le_mul_right _ hE
  calc
    Nat.card X*Nat.card E ≤ Nat.card X*(2*Nat.card Ev) := Nat.mul_le_mul_left _ he
    _ = 2*(Nat.card Ev*Nat.card X) := by ring
    _ = _ := by rw [hpr]; ring

/-- At least half of all maps into a space no smaller than their domain are
injective; at least half in the reverse direction are surjective. -/
theorem half_rectangular_maps {K U D : Type*} [Field K] [Fintype K]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    (hq : 3 ≤ Fintype.card K) (h : finrank K U ≤ finrank K D) :
    Nat.card (U →ₗ[K] D) ≤ 2*Nat.card {x : U →ₗ[K] D // Function.Injective x} ∧
    Nat.card (D →ₗ[K] U) ≤ 2*Nat.card {x : D →ₗ[K] U // Function.Surjective x} := by
  obtain ⟨a,hai⟩ := finrank_le_iff_exists_linearMap.mp h
  obtain ⟨b,hab⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hai)
  have hbs : Function.Surjective b := fun u => ⟨a u,LinearMap.congr_fun hab u⟩
  constructor
  · apply half_inputs_from_aut hq (a.lcomp K D)
    · intro x; refine ⟨x.comp b, ?_⟩
      change (x.comp b).comp a=x
      rw [LinearMap.comp_assoc,hab,LinearMap.comp_id]
    · intro g; exact g.injective.comp hai
  · apply half_inputs_from_aut hq (LinearMap.compRight K b)
    · intro x; refine ⟨a.comp x, ?_⟩
      change b.comp (a.comp x)=x
      rw [←LinearMap.comp_assoc,hab,LinearMap.id_comp]
    · intro g; exact hbs.comp g.surjective


/-- The independent-tag representation is an equivalence of the *whole*
rectangular common pair of maps, not separate existential witnesses. -/
noncomputable def unpackFrames {K ι D : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup D] [Module K D]
    (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] :
    ((((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i)) ≃
      ((i : ι) → (U i →ₗ[K] D) × (D →ₗ[K] U i)) where
  toFun p i := ⟨p.1.comp (LinearMap.single K U i),(LinearMap.proj i).comp p.2⟩
  invFun p := ⟨LinearMap.lsum K U K (fun i => (p i).1),LinearMap.pi (fun i => (p i).2)⟩
  left_inv p := by
    apply Prod.ext
    · exact (LinearMap.lsum K U K).apply_symm_apply p.1
    · rfl
  right_inv p := by
    funext i
    apply Prod.ext
    · exact congrFun ((LinearMap.lsum K U K).symm_apply_apply (fun j => (p j).1)) i
    · rfl

/-- A uniform constructive lower density of the common, good block-frame
locus: at least 1/4 per tag, regardless of field size ≥3 and ranks. -/
theorem card_good_frames_lower {K ι D : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup D] [Module K D] [Module.Finite K D]
    (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (hq : 3≤Fintype.card K) (h : ∀ i,finrank K (U i)≤finrank K D) :
    Nat.card ((((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i)) ≤
      4^(Fintype.card ι) *
        Nat.card {p : (((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i) // GoodBlockFrame U p} := by
  classical
  let V (i : ι) := (U i →ₗ[K] D) × (D →ₗ[K] U i)
  let P (i : ι) (v : V i) := Function.Injective v.1 ∧ Function.Surjective v.2
  let e := unpackFrames (K:=K) (D:=D) U
  let eg := e.subtypeEquiv (p:=GoodBlockFrame U) (q:=fun p => ∀ i,P i (p i)) (by
    intro p
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩)
  have hb (i : ι) : Nat.card (V i) ≤ 4*Nat.card {p : V i // P i p} := by
    let ei : {p : V i // P i p} ≃
      {x : U i →ₗ[K] D // Function.Injective x} × {y : D →ₗ[K] U i // Function.Surjective y} :=
      { toFun := fun p => ⟨⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2⟩⟩
        invFun := fun t => ⟨⟨t.1.1,t.2.1⟩,t.1.2,t.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hl := half_rectangular_maps (K:=K) hq (h i)
    rw [Nat.card_congr ei,Nat.card_prod]
    rw [Nat.card_prod]
    exact (Nat.mul_le_mul hl.1 hl.2).trans_eq (by ring)
  rw [Nat.card_congr e,Nat.card_congr eg,Nat.card_congr
    (Equiv.subtypePiEquivPi (p:=P)),Nat.card_pi,Nat.card_pi]
  refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hb i)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ]

/-- Finite-field raw split-frame theorem: under the numerical POVM
conditions, all sufficiently large finite fields admit one actual pair of
frames simultaneously separating every coefficient tuple. No generic-rank
assumption, input frame, transversality or conditional matching is required.
The explicit field size below is conservative. -/
theorem exists_split_frames {K ι D : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup D] [Module K D] [Module.Finite K D]
    (U : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (hd : 0<finrank K D) (hr : ∀ i,finrank K (U i)≤finrank K D)
    (hp : ∀ i j, i≠j → finrank K (U i)+finrank K (U j)≤finrank K D)
    (hg : ∑ i,(finrank K (U i))^2 ≤ (finrank K D)^2)
    (hq : 3≤Fintype.card K)
    (hsize : 4^(Fintype.card ι)*((∏ i,(finrank K (U i)+1))*2^Fintype.card ι*
      (2*(finrank K D+1))) < Fintype.card K - 1) :
    ∃ x : ((i : ι) → U i) →ₗ[K] D, ∃ y : D →ₗ[K] (i : ι) → U i,
      GoodBlockFrame U (x,y) ∧ Function.Injective (fun M : ∀ i,U i →ₗ[K] U i =>
        (x.comp (LinearMap.piMap M)).comp y) := by
  classical
  let R := (((i : ι) → U i) →ₗ[K] D) × (D →ₗ[K] (i : ι) → U i)
  let C := (i : ι) → U i →ₗ[K] U i
  let f (p : R) (M : C) := (p.1.comp (LinearMap.piMap M)).comp p.2
  let Good := {p : R // GoodBlockFrame U p}
  let Bad := {p : R // GoodBlockFrame U p ∧ ∃ M : C, M≠0 ∧ f p M=0}
  haveI : Finite (((i : ι) → U i) →ₗ[K] D) := Module.finite_of_finite K
  haveI : Finite (D →ₗ[K] (i : ι) → U i) := Module.finite_of_finite K
  have allpos : 0<Nat.card R := Nat.card_pos
  have lower := card_good_frames_lower (D:=D) U hq hr
  have upper := card_good_frames_with_relation (D:=D) U hq hd hp hg
  let a := 4^Fintype.card ι
  let b := (∏ i,(finrank K (U i)+1))*2^Fintype.card ι*(2*(finrank K D+1))
  let q := Fintype.card K
  change Nat.card R ≤ a*Nat.card Good at lower
  change Nat.card Bad*(q-1) ≤ b*Nat.card R at upper
  change a*b<q-1 at hsize
  have hno : ∃ p : Good,¬∃ M : C, M≠0 ∧ f p.1 M=0 := by
    by_contra! hh
    have e : Good ≃ Bad :=
      { toFun := fun p => ⟨p.1,p.2,hh p⟩
        invFun := fun p => ⟨p.1,p.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr e] at upper
    have : Nat.card R*(q-1) ≤ Nat.card R*(a*b) := calc
      _ ≤ a*Nat.card Good*(q-1) := Nat.mul_le_mul_right _ lower
      _ = a*(Nat.card Good*(q-1)) := Nat.mul_assoc _ _ _
      _ ≤ a*(b*Nat.card R) := Nat.mul_le_mul_left _ upper
      _ = _ := by ring
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hsize allpos)) this
  obtain ⟨p,hp0⟩ := hno
  refine ⟨p.1.1,p.1.2,p.2,?_⟩
  intro M N heq
  by_contra hMN
  apply hp0
  refine ⟨M-N, sub_ne_zero.mpr hMN, ?_⟩
  have hdiff : LinearMap.piMap (M-N) = LinearMap.piMap M - LinearMap.piMap N := by ext; rfl
  dsimp only [f]
  dsimp only at heq
  rw [hdiff, LinearMap.comp_sub,LinearMap.sub_comp,heq,sub_self]

#print axioms coordAut
#print axioms coordAut_injective
#print axioms half_inputs_from_aut
#print axioms half_rectangular_maps
#print axioms unpackFrames
#print axioms card_good_frames_lower
#print axioms exists_split_frames
end RankClosure
