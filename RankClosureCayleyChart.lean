import RankClosureCayley

/-! Phase selection and direct skew extension of an arbitrary complex isometry. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix Polynomial
open RankClosure.Univariate
open scoped BigOperators Matrix ComplexOrder

theorem exists_phase_test {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ∃ p : ℕ, (1+ratPhase p • A).det≠0 := by
  let F : Matrix n n (Polynomial ℂ) := 1+ (X : Polynomial ℂ) • A.map C
  have he (t : ℂ) : F.det.eval t = (1+t • A).det := by
    have hh := (Polynomial.evalRingHom t).map_det F
    change F.det.eval t=(atComplex t F).det at hh
    rw [hh]; congr 1
    ext x y
    simp [F,atComplex,Matrix.one_apply,apply_ite (eval t),Matrix.smul_apply,smul_eq_mul]
    exact mul_comm _ _
  have hf : F.det≠0 := by
    intro h; have z := he 0; simp [h] at z
  by_contra! hz
  apply hf
  apply eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective ratPhase_injective).mono
  rintro _ ⟨k,rfl⟩; exact (he _).trans (hz _)

theorem isometry_cayley_up_to_phase {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (J W : Matrix m n ℂ) (hJ : Jᴴ*J=1) (hW : Wᴴ*W=1) :
    ∃ p : ℕ, ∃ D : Matrix m m ℂ,Dᴴ= -D ∧ cayleyStack D J=ratPhase p • W := by
  classical
  obtain ⟨p,hp⟩ := exists_phase_test (Jᴴ*W)
  let W' := ratPhase p • W
  have hW' : W'ᴴ*W'=1 := by
    simp [W',Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hW]
    change (ratPhase p * star (ratPhase p)) • (1 : Matrix n n ℂ) = 1
    rw [mul_comm,ratPhase_unit,one_smul]
  let X := W'+J
  let Y := W'-J
  have hleft : Jᴴ*X=1+ratPhase p • (Jᴴ*W) := by simp [X,W',Matrix.mul_add,Matrix.mul_smul,hJ,add_comm]
  have hi : Function.Injective X.mulVec := injective_of_det_left_test X Jᴴ (hleft ▸ hp)
  obtain ⟨R,hR⟩ := exists_left_test X hi
  have hY : (Yᴴ*X)ᴴ= -(Yᴴ*X) := by
    simp only [X,Y,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_add,hJ,hW']
    abel
  obtain ⟨D,hD,hd⟩ := exists_skew_extension X Y R hR hY
  have he : (1-D)*W'=(1+D)*J := by
    change D*(W'+J)=W'-J at hd
    rw [Matrix.mul_add] at hd
    simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul]
    abel_nf at hd ⊢
    exact sub_eq_iff_eq_add'.mp (by abel_nf; grind)
  refine ⟨p,D,hD,?_⟩
  unfold cayleyStack
  rw [←he,Matrix.nonsing_inv_mul_cancel_left _ _ (skew_denom_unit D hD)]

def coordinateStack {m n : Type*} [DecidableEq m] (e : n ↪ m) : Matrix m n ℂ :=
  fun a j => if a=e j then 1 else 0

theorem coordinateStack_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : n↪m) : (coordinateStack e)ᴴ * coordinateStack e=1 := by
  ext i j
  simp [coordinateStack,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    apply_ite (starRingEnd ℂ),eq_comm]

#print axioms isometry_cayley_up_to_phase
end RankClosure.Grid
