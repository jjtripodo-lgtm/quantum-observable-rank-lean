module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace RankClosure.Univariate

open Polynomial

theorem common_real_nonroot (f g : Polynomial ℂ) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ t : ℝ, f.eval (t : ℂ) ≠ 0 ∧ g.eval (t : ℂ) ≠ 0 := by
  by_contra! h
  have hsub : Set.range Complex.ofReal ⊆ {z | (f*g).IsRoot z} := by
    rintro z ⟨t,rfl⟩
    change (f*g).eval (t : ℂ) = 0
    rw [eval_mul]
    by_cases ht : f.eval (t : ℂ) = 0
    · simp [ht]
    · simp [h t ht]
  have hinf := (Set.infinite_range_of_injective Complex.ofReal_injective).mono hsub
  exact mul_ne_zero hf hg (eq_zero_of_infinite_isRoot _ hinf)

def atComplex {m n : Type*} (t : ℂ) (A : Matrix m n (Polynomial ℂ)) :
    Matrix m n ℂ := A.map (Polynomial.eval t)

theorem common_real_nonsingular {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (F : Matrix m m (Polynomial ℂ)) (G : Matrix n n (Polynomial ℂ))
    (z w : ℂ) (hF : (atComplex z F).det ≠ 0) (hG : (atComplex w G).det ≠ 0) :
    ∃ t : ℝ, (atComplex (t : ℂ) F).det ≠ 0 ∧ (atComplex (t : ℂ) G).det ≠ 0 := by
  have hdF (x : ℂ) : (atComplex x F).det = F.det.eval x :=
    ((Polynomial.evalRingHom x).map_det F).symm
  have hdG (x : ℂ) : (atComplex x G).det = G.det.eval x :=
    ((Polynomial.evalRingHom x).map_det G).symm
  have hf : F.det ≠ 0 := by
    intro h
    apply hF
    rw [hdF, h, eval_zero]
  have hg : G.det ≠ 0 := by
    intro h
    apply hG
    rw [hdG, h, eval_zero]
  obtain ⟨t, htF, htG⟩ := common_real_nonroot _ _ hf hg
  exact ⟨t, hdF _ ▸ htF, hdG _ ▸ htG⟩

theorem atComplex_mul {l m n : Type*} [Fintype m]
    (z : ℂ) (A : Matrix l m (Polynomial ℂ)) (B : Matrix m n (Polynomial ℂ)) :
    atComplex z (A*B) = atComplex z A * atComplex z B := by
  ext i j
  simp [atComplex, Matrix.mul_apply, eval_finsetSum, eval_mul]

theorem common_real_injective_of_left_test {m n u v : Type*}
    [Fintype m] [Fintype n] [Fintype u] [Fintype v]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix u m (Polynomial ℂ)) (B : Matrix v n (Polynomial ℂ))
    (L : Matrix m u (Polynomial ℂ)) (M : Matrix n v (Polynomial ℂ))
    (z w : ℂ) (hA : (atComplex z (L*A)).det ≠ 0)
    (hB : (atComplex w (M*B)).det ≠ 0) :
    ∃ t : ℝ, Function.Injective (atComplex (t : ℂ) A).mulVec ∧
      Function.Injective (atComplex (t : ℂ) B).mulVec := by
  obtain ⟨t, htA, htB⟩ := common_real_nonsingular _ _ z w hA hB
  have h1 : Function.Injective (atComplex (t : ℂ) (L*A)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr htA))
  have h2 : Function.Injective (atComplex (t : ℂ) (M*B)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr htB))
  refine ⟨t,?_,?_⟩
  · intro x y h
    apply h1
    rw [atComplex_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec]
  · intro x y h
    apply h2
    rw [atComplex_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec]

/-- A common quadratic interpolation: at the non-real point the vanishing
term retains the polarized data; at zero it pins the independent stack. -/
noncomputable def quadraticPath (e x y s : ℂ) : Polynomial ℂ :=
  C ((x+y)/2) + C (e*((x-y)/2))*X + (1+X^2)*C (s-(x+y)/2)

theorem quadraticPath_at_zero (e x y s : ℂ) :
    (quadraticPath e x y s).eval 0 = s := by
  simp only [quadraticPath, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  ring

theorem quadraticPath_at_negI_left (x y s : ℂ) :
    (quadraticPath Complex.I x y s).eval (-Complex.I) = x := by
  simp only [quadraticPath, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  have hi := Complex.I_mul_I
  have hz : (-Complex.I)^2 = -1 := by rw [neg_sq, pow_two, hi]
  rw [hz]
  have ht : Complex.I * ((x-y)/2) * (-Complex.I) = (x-y)/2 := by
    calc
      _ = -(Complex.I * Complex.I)*((x-y)/2) := by ring
      _ = _ := by simp [hi]
  rw [ht]
  ring

theorem quadraticPath_at_negI_right (x y s : ℂ) :
    (quadraticPath (-Complex.I) x y s).eval (-Complex.I) = y := by
  simp only [quadraticPath, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  have hi := Complex.I_mul_I
  have hz : (-Complex.I)^2 = -1 := by rw [neg_sq, pow_two, hi]
  rw [hz]
  have ht : (-Complex.I) * ((x-y)/2) * (-Complex.I) = -((x-y)/2) := by
    calc
      _ = (Complex.I * Complex.I)*((x-y)/2) := by ring
      _ = _ := by simp [hi]
  rw [ht]
  ring

theorem quadraticPath_real_conjugacy (x y s t : ℝ) :
    star ((quadraticPath Complex.I (x : ℂ) (y : ℂ) (s : ℂ)).eval (t : ℂ)) =
    (quadraticPath (-Complex.I) (x : ℂ) (y : ℂ) (s : ℂ)).eval (t : ℂ) := by
  change (starRingEnd ℂ) _ = _
  simp [quadraticPath, Complex.conj_I, map_ofNat]


end RankClosure.Univariate

#print axioms RankClosure.Univariate.common_real_nonroot
#print axioms RankClosure.Univariate.common_real_nonsingular
#print axioms RankClosure.Univariate.common_real_injective_of_left_test
#print axioms RankClosure.Univariate.quadraticPath_real_conjugacy
#print axioms RankClosure.Univariate.quadraticPath_at_zero
#print axioms RankClosure.Univariate.quadraticPath_at_negI_left
#print axioms RankClosure.Univariate.quadraticPath_at_negI_right
