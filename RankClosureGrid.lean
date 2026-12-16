import RankClosureFlagClassification

/-! A deterministic one-coordinate grid lemma for two literal left-tested
matrices. The sharp individual-degree estimate ignores the number of rows. -/
set_option warningAsError true
namespace RankClosure.Grid
open Polynomial Matrix
open RankClosure.Univariate
open scoped BigOperators Matrix

theorem degree_det_columns {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (Polynomial ℂ)) (cost : n→ℕ) (ha : ∀ x y,(A x y).natDegree≤cost y) :
    A.det.natDegree ≤ ∑ j,cost j := by
  classical
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_mul_le ..).trans ?_
  simp only [natDegree_intCast,zero_add]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun j _=> ha _ j))

theorem degree_det_left_test {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (Polynomial ℂ)) (L : Matrix n m ℂ) (cost : n→ℕ)
    (h : ∀ x y,(A x y).natDegree≤cost y) :
    ((L.map C)*A).det.natDegree≤∑j,cost j := by
  apply degree_det_columns _ cost
  intro x y
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro z _
  exact (natDegree_C_mul_le (L x z) (A z y)).trans (h z y)

theorem exists_small_nonroot (p : Polynomial ℂ) (m : ℕ) (hp : p≠0) (hd : p.natDegree≤m) :
    ∃ k : Fin (m+1), p.eval (k.val : ℂ)≠0 := by
  by_contra! h
  apply hp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f:=fun k : Fin (m+1)=>(k.val : ℂ))
  · intro x y hxy; exact Fin.ext (Nat.cast_injective hxy)
  · exact h
  · simpa using hd

theorem grid_all_coordinates {v : Type*} [Fintype v] [DecidableEq v] (bound : v→ℕ)
    (good : (v→ℝ)→Prop) (x₀ : v→ℝ) (hx₀ : good x₀)
    (step : ∀ x,good x→∀ z,∃ k : Fin (bound z+1),good (Function.update x z (k.val:ℝ))) :
    ∃ x,good x ∧ ∀ z,∃ k : Fin (bound z+1),x z=(k.val:ℝ) := by
  classical
  have aux (s : Finset v) : ∃ x,good x ∧ ∀ z∈s,∃ k : Fin (bound z+1),x z=(k.val:ℝ) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x₀,hx₀,by simp⟩
    | @insert z s hzs ih =>
      obtain ⟨x,hx,hh⟩ := ih
      obtain ⟨k,hk⟩ := step x hx z
      refine ⟨_,hk,?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact ⟨k,Function.update_self ..⟩
      · obtain ⟨l,hl⟩ := hh w hw
        have hwz : w≠z := fun e=>hzs (e ▸ hw)
        exact ⟨l,(Function.update_of_ne hwz ..).trans hl⟩
  simpa using aux Finset.univ

theorem exists_left_test {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (hi : Function.Injective A.mulVec) : ∃ L : Matrix n m ℂ,L*A=1 := by
  obtain ⟨l,hl⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨l.toMatrix',?_⟩
  apply Matrix.toLin'.injective
  change Matrix.mulVecLin (l.toMatrix' * A) = Matrix.mulVecLin 1
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one]
  change (Matrix.toLin' (LinearMap.toMatrix' l)).comp _=_
  simpa only [Matrix.toLin'_toMatrix'] using hl

theorem injective_of_det_left_test {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (L : Matrix n m ℂ) (h : (L*A).det≠0) : Function.Injective A.mulVec := by
  have h1 := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  intro x y he; apply h1; rw [←Matrix.mulVec_mulVec,he,Matrix.mulVec_mulVec]

#print axioms degree_det_left_test
#print axioms grid_all_coordinates
end RankClosure.Grid
