module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-! Exact finite-field counting in the elementary proof of the rank theorem.
Counts are literal cardinalities of spaces of matrices. -/



namespace RankClosure
open Module LinearMap Matrix
open scoped BigOperators Matrix

/-- All maps killing a fixed subspace are exactly maps out of its quotient. -/
noncomputable def zeroCompEquiv {K X Y Z : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] (v : Z →ₗ[K] X) :
    {f : X →ₗ[K] Y // f.comp v = 0} ≃ ((X ⧸ LinearMap.range v) →ₗ[K] Y) where
  toFun f := (LinearMap.range v).liftQ f.val (by
    rintro _ ⟨z,rfl⟩
    exact LinearMap.congr_fun f.property z)
  invFun f := ⟨f.comp (LinearMap.range v).mkQ, by
    ext z
    change f ((LinearMap.range v).mkQ (v z)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (LinearMap.range v)).mpr (LinearMap.mem_range_self v z), map_zero]⟩
  left_inv _ := Subtype.ext ((LinearMap.range v).liftQ_mkQ _ _)
  right_inv f := by
    ext x
    rfl

/-- Counts annihilating linear maps in every finite field, with no large-q
assumption. -/
theorem card_zero_comp {K X Y Z : Type*} [Field K] [Fintype K]
    [AddCommGroup X] [Module K X] [Module.Finite K X]
    [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    [AddCommGroup Z] [Module K Z] (v : Z →ₗ[K] X) :
    Nat.card {f : X →ₗ[K] Y // f.comp v = 0} =
      Fintype.card K ^ ((finrank K X - finrank K (LinearMap.range v)) * finrank K Y) := by
  rw [Nat.card_congr (zeroCompEquiv v), Module.natCard_eq_pow_finrank (K:=K),
    Nat.card_eq_fintype_card, Module.finrank_linearMap, Submodule.finrank_quotient]

/-- Given the literal matrix V, the literal U with U*V=0 are counted exactly,
including rank zero, full rank, empty rows and empty columns. -/
theorem card_matrix_annihilators {K : Type*} [Field K] [Fintype K] (d L s : ℕ)
    (V : Matrix (Fin L) (Fin s) K) :
    Nat.card {U : Matrix (Fin d) (Fin L) K // U*V=0} =
      Fintype.card K ^ ((L-V.rank)*d) := by
  let e : {U : Matrix (Fin d) (Fin L) K // U*V=0} ≃
      {f : (Fin L → K) →ₗ[K] (Fin d → K) // f.comp V.mulVecLin=0} :=
    (Matrix.toLin' : Matrix (Fin d) (Fin L) K ≃ₗ[K] _).toEquiv.subtypeEquiv (by
      intro U
      change U*V=0 ↔ U.mulVecLin.comp V.mulVecLin=0
      rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_zero (R:=K) (m:=Fin d) (n:=Fin s)]
      exact ⟨congrArg Matrix.mulVecLin, fun h => Matrix.mulVec_injective (congrArg DFunLike.coe h)⟩)
  rw [Nat.card_congr e, card_zero_comp]
  simp [Matrix.rank]

/-- A rank-k map and a change of gauge in the factorization inject into
pairs of unrestricted maps through k coordinates. Each orbit is a literal
free GL(k)-orbit: no algebraic-geometric dimension assumption is used. -/
theorem rank_factor_orbit_count {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (k : ℕ) :
    Nat.card {T : V →ₗ[K] W // finrank K (LinearMap.range T) = k} *
      Nat.card (GL (Fin k) K) ≤
      Fintype.card K ^ ((finrank K V + finrank K W)*k) := by
  classical
  let D := Fin k → K
  let Tm := {T : V →ₗ[K] W // finrank K (LinearMap.range T)=k}
  let G := GL (Fin k) K
  let U : G ≃* (D ≃ₗ[K] D) := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K D)
  let E (t : Tm) : D ≃ₗ[K] LinearMap.range t.1 :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [D] using t.2.symm)
  let F (p : Tm × G) : (D →ₗ[K] W) × (V →ₗ[K] D) :=
    let e := (U p.2).trans (E p.1)
    ⟨(LinearMap.range p.1.1).subtype.comp e.toLinearMap,
      e.symm.toLinearMap.comp p.1.1.rangeRestrict⟩
  have hcomp (p : Tm × G) : (F p).1.comp (F p).2=p.1.1 := by
    ext x
    change (((U p.2).trans (E p.1)) (((U p.2).trans (E p.1)).symm
        (p.1.1.rangeRestrict x)) : W) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hfinj : Function.Injective F := by
    rintro ⟨t,g⟩ ⟨u,h⟩ eq
    have htu : t=u := Subtype.ext <| calc
      t.1 = _ := (hcomp (t,g)).symm
      _ = _ := congrArg (fun p : (D →ₗ[K] W) × (V →ₗ[K] D) => p.1.comp p.2) eq
      _ = u.1 := hcomp (u,h)
    subst u
    congr 1
    apply U.injective
    apply LinearEquiv.ext
    intro x
    apply (E t).injective
    apply Subtype.ext
    exact congrArg (fun p : (D →ₗ[K] W) × (V →ₗ[K] D) => p.1 x) eq
  letI : Finite (D →ₗ[K] W) := Module.finite_of_finite K
  letI : Finite (V →ₗ[K] D) := Module.finite_of_finite K
  have hcnt := Nat.card_le_card_of_injective F hfinj
  change Nat.card (Tm × G) ≤ Nat.card ((D →ₗ[K] W) × (V →ₗ[K] D)) at hcnt
  rw [Nat.card_prod, Nat.card_prod,
      Module.natCard_eq_pow_finrank (K:=K) (V:=D →ₗ[K] W),
      Module.natCard_eq_pow_finrank (K:=K) (V:=V →ₗ[K] D),
      Module.finrank_linearMap, Module.finrank_linearMap, ← pow_add] at hcnt
  simpa [D, Nat.add_mul, Nat.mul_comm k, Nat.add_comm] using hcnt

private theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℚ)
    (h0 : ∀ i, 0≤x i) (h1 : ∀ i, x i≤1) :
    1 - s.sum x ≤ s.prod (fun i => 1-x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hu := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 i))
    have hv := mul_nonneg (h0 i) (Finset.sum_nonneg (fun j _ => h0 j) : 0≤s.sum x)
    nlinarith only [hu,hv]

/-- The constant two in the uniform rank-stratum bound does not grow with
the dimensions. This is the finite-product estimate in manuscript Lemma 3. -/
theorem half_full_gauge_group (K : Type*) [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) (k : ℕ) :
    (Fintype.card K)^(k*k) ≤ 2*Nat.card (GL (Fin k) K) := by
  let q : ℚ := Fintype.card K
  have hq3 : (3:ℚ) ≤ q := by dsimp [q]; exact_mod_cast hq
  have hpos : 0<q := by linarith
  have hq1 : 1≤q := by linarith
  have hpow : 0<q^k := pow_pos hpos k
  have ho (j : Fin k) : q^j.val ≤ q^k := pow_le_pow_right₀ hq1 j.isLt.le
  have hc := one_sub_sum_le_prod Finset.univ (fun j : Fin k => q^j.val/q^k)
    (fun j => div_nonneg (pow_nonneg hpos.le _) hpow.le)
    (fun j => (div_le_iff₀ hpow).mpr (by simpa using ho j))
  have hsum : (∑ j : Fin k, q^j.val/q^k) ≤ 1/2 := by
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range, div_le_iff₀ hpow]
    have hg := geom_sum_mul q k
    have hs : 0 ≤ (Finset.range k).sum (fun j => q^j) :=
      Finset.sum_nonneg fun j _ => pow_nonneg hpos.le j
    nlinarith only [hg, mul_nonneg hs (sub_nonneg.mpr hq3)]
  have heq : (∏ j : Fin k, (1 - q^j.val / q^k)) =
      (∏ j : Fin k, (q^k-q^j.val)) / q^(k*k) := by
    symm
    rw [pow_mul, ← Fin.prod_const k (q^k), ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [sub_div, div_self hpow.ne']
  rw [heq] at hc
  have hl : (1/2:ℚ) ≤ (∏ j : Fin k, (q^k-q^j.val))/q^(k*k) := by linarith only [hc,hsum]
  have ht := (le_div_iff₀ (pow_pos hpos (k*k))).mp hl
  have hh : q^(k*k) ≤ 2*(∏ j : Fin k, (q^k-q^j.val)) := by linarith only [ht]
  rw [Matrix.card_GL_field]
  have hle (j : Fin k) : (Fintype.card K)^j.val ≤ (Fintype.card K)^k :=
    Nat.pow_le_pow_right (by omega) j.isLt.le
  dsimp [q] at hh
  simp only [← Nat.cast_pow, ← Nat.cast_sub (hle _)] at hh
  exact_mod_cast hh

/-- Uniform rank-stratum upper bound in Lemma 3 for actual m-by-n matrices.
The constant 2 is independent of m,n,k and the characteristic; the statement
also treats impossible rank strata as empty. -/
theorem card_rank_matrices_le (K : Type*) [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) (m n k : ℕ) :
    Nat.card {A : Matrix (Fin m) (Fin n) K // A.rank=k} ≤
      2*(Fintype.card K)^(k*(m+n-k)) := by
  classical
  let q := Fintype.card K
  by_cases hk : k≤m+n
  · let e := (Matrix.toLin' : Matrix (Fin m) (Fin n) K ≃ₗ[K] _).toEquiv.subtypeEquiv
          (p:= fun A => A.rank=k)
          (q:= fun T => finrank K (LinearMap.range T)=k) (fun _ => Iff.rfl)
    rw [Nat.card_congr e]
    let C := Nat.card {T : (Fin n → K) →ₗ[K] (Fin m → K) // finrank K T.range=k}
    change C ≤ 2*q^(k*(m+n-k))
    have hmul : C*Nat.card (GL (Fin k) K) ≤ q^((n+m)*k) := by
      simpa [C, q] using rank_factor_orbit_count (K:=K) (V:=Fin n→K) (W:=Fin m→K) k
    have hGL := half_full_gauge_group K hq k
    have hh : C*q^(k*k) ≤ (2*q^(k*(m+n-k)))*q^(k*k) := calc
      C*q^(k*k) ≤ C*(2*Nat.card (GL (Fin k) K)) := Nat.mul_le_mul_left C hGL
      _ = 2*(C*Nat.card (GL (Fin k) K)) := by ring
      _ ≤ 2*q^((n+m)*k) := Nat.mul_le_mul_left 2 hmul
      _ = _ := by
        rw [Nat.mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hk,
          Nat.add_comm n m, Nat.mul_comm (m+n) k]
    exact Nat.le_of_mul_le_mul_right hh (Nat.pow_pos (by dsimp [q]; omega))
  · haveI : IsEmpty {A : Matrix (Fin m) (Fin n) K // A.rank=k} :=
      ⟨fun a => hk ((a.2 ▸ a.1.rank_le_width).trans (Nat.le_add_left n m))⟩
    simp

/-- Exact joint count of rectangular matrix pairs whose product vanishes,
stratified by the literal rank of the right matrix. -/
theorem card_zero_product_stratum (K : Type*) [Field K] [Fintype K] (d L s : ℕ) :
    Nat.card {xy : Matrix (Fin d) (Fin L) K × Matrix (Fin L) (Fin d) K //
      xy.1*xy.2 = 0 ∧ xy.2.rank=s} =
    Nat.card {V : Matrix (Fin L) (Fin d) K // V.rank=s} *
      Fintype.card K ^ ((L-s)*d) := by
  classical
  let S := {V : Matrix (Fin L) (Fin d) K // V.rank=s}
  let F (v : S) := {U : Matrix (Fin d) (Fin L) K // U*v.val=0}
  let e : {xy : Matrix (Fin d) (Fin L) K × Matrix (Fin L) (Fin d) K //
      xy.1*xy.2 = 0 ∧ xy.2.rank=s} ≃ Sigma F := {
    toFun := fun x => ⟨⟨x.1.2,x.2.2⟩,⟨x.1.1,x.2.1⟩⟩
    invFun := fun z => ⟨⟨z.2.1,z.1.1⟩,z.2.2,z.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hg (v : S) : Nat.card (F v) = Fintype.card K ^ ((L-s)*d) := by
    simpa only [F,v.property] using card_matrix_annihilators d L d v.val
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  rfl

/-- Division-free version of the uniform probability estimate for each rank
stratum of the product-zero event. The exponent on the right is the number
of freely chosen entries minus the true incidence codimension. -/
theorem card_zero_product_stratum_le (K : Type*) [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) (d L s : ℕ) (hs : s≤L) :
    Nat.card {xy : Matrix (Fin d) (Fin L) K × Matrix (Fin L) (Fin d) K //
      xy.1*xy.2 = 0 ∧ xy.2.rank=s} ≤
      2*Fintype.card K ^ (d*L+s*(L-s)) := by
  rw [card_zero_product_stratum]
  have ht := Nat.mul_le_mul_right ((Fintype.card K)^((L-s)*d)) (card_rank_matrices_le K hq L d s)
  have he : s*(L+d-s)+(L-s)*d=d*L+s*(L-s) := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hs
    simp only [Nat.add_sub_cancel_left, Nat.add_assoc]
    ring
  simpa only [Nat.mul_assoc, ← pow_add, he] using ht

#print axioms zeroCompEquiv
#print axioms card_zero_comp
#print axioms card_matrix_annihilators
#print axioms rank_factor_orbit_count
#print axioms half_full_gauge_group
#print axioms card_rank_matrices_le
#print axioms card_zero_product_stratum
#print axioms card_zero_product_stratum_le
end RankClosure
