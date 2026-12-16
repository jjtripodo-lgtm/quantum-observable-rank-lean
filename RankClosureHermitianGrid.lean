import RankClosureGridLines

/-! Hermitian Cayley parameters: precisely one independent real coordinate per
ordered pair, hence N² coordinates. An upper off-diagonal takes its real part
from (x,y) and its imaginary part from (y,x). -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix Polynomial
open RankClosure.Univariate
open scoped BigOperators Matrix ComplexOrder

def hermEntries {m R : Type*} [LinearOrder m] [Ring R] (I : R) (c : m×m→R) : Matrix m m R :=
  fun x y=> if x=y then c (x,x) else if x<y then c (x,y)+c (y,x)*I else c (y,x)-c (x,y)*I

def hermReal {m : Type*} [LinearOrder m] (f : m×m→ℝ) : Matrix m m ℂ :=
  hermEntries Complex.I (fun a=>(f a:ℂ))

theorem hermReal_hermitian {m : Type*} [LinearOrder m] (f : m×m→ℝ) :
    (hermReal f)ᴴ=hermReal f := by
  ext x y
  rcases lt_trichotomy x y with h|h|h <;>
    simp [hermReal,hermEntries,h,Matrix.conjTranspose_apply,ne_of_lt,ne_of_gt,not_lt_of_ge,
      le_of_lt,sub_eq_add_neg,mul_comm]

theorem hermReal_surjective {m : Type*} [LinearOrder m] (H : Matrix m m ℂ) (hH : Hᴴ=H) :
    ∃ f,hermReal f=H := by
  let f : m×m→ℝ := fun (x,y) => if x≤y then (H x y).re else (H y x).im
  have hstar (x y : m) : star (H y x)=H x y := congrFun (congrFun hH x) y
  refine ⟨f,?_⟩; ext x y
  rcases lt_trichotomy x y with h|rfl|h
  · simp [hermReal,hermEntries,f,h,h.ne,le_of_lt h,not_le_of_gt h]
  · have im := congrArg Complex.im (hstar x x)
    have hzero : (H x x).im=0 := by simp at im; linarith
    simp [hermReal,hermEntries,f]
    exact Complex.ext (by simp) (by simp [hzero])
  · rw [←hstar x y]
    have hz:=congrArg star (Complex.re_add_im (H y x))
    simpa [hermReal,hermEntries,f,h,h.ne',not_lt_of_ge h.le,not_le_of_gt h,h.le,
      sub_eq_add_neg,Complex.star_def,mul_comm] using hz

def skewReal {m : Type*} [LinearOrder m] (f : m×m→ℝ) := Complex.I • hermReal f

theorem skewReal_skew {m : Type*} [LinearOrder m] (f : m×m→ℝ) : (skewReal f)ᴴ= -(skewReal f) := by
  simp [skewReal,Matrix.conjTranspose_smul,hermReal_hermitian]

theorem skewReal_surjective {m : Type*} [LinearOrder m] (D : Matrix m m ℂ) (hD : Dᴴ= -D) :
    ∃ f,skewReal f=D := by
  have hh : ((-Complex.I) • D)ᴴ= (-Complex.I) • D := by simp [Matrix.conjTranspose_smul,hD]
  obtain ⟨f,hf⟩ := hermReal_surjective _ hh
  exact ⟨f,by simp [skewReal,hf,smul_smul]⟩

noncomputable def skewLine {m : Type*} [LinearOrder m] (f : m×m→ℝ) (z : m×m) :
    Matrix m m (Polynomial ℂ) := (C Complex.I) • hermEntries (C Complex.I) (entryLine f z)

theorem skewLine_eval {m : Type*} [LinearOrder m] (f : m×m→ℝ) (z : m×m) (u : ℝ) :
    atComplex (u:ℂ) (skewLine f z)=skewReal (Function.update f z u) := by
  ext x y
  by_cases he : x=y <;> by_cases h : x<y <;>
    simp [skewLine,skewReal,hermReal,hermEntries,atComplex,Matrix.smul_apply,smul_eq_mul,
      he,h,entryLine_eval,eval_sub]

theorem skewLine_degree {m : Type*} [LinearOrder m] (f : m×m→ℝ) (z a : m×m) :
    ((skewLine f z) a.1 a.2).natDegree≤1 := by
  have h (v : m×m) : (entryLine f z v).natDegree≤1 := by
    simpa using entryLine_natDegree f z v True (by simp)
  apply (natDegree_C_mul_le ..).trans
  dsimp only [hermEntries]
  split
  · apply h
  · split
    · exact natDegree_add_le_of_degree_le (h _) ((natDegree_mul_C_le _ _).trans (h _))
    · exact natDegree_sub_le_of_le (h _) ((natDegree_mul_C_le _ _).trans (h _))

#print axioms skewReal_surjective
#print axioms skewLine_degree
end RankClosure.Grid
