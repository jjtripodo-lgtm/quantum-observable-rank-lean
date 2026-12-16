import RankClosureGrid

/-! An explicit real or imaginary coordinate of one raw Kraus matrix varies
in only those product columns in which the matrix appears, and in one stack column. -/
set_option warningAsError true
namespace RankClosure.Grid
open Polynomial Matrix
open RankClosure.Univariate
open scoped BigOperators Matrix

abbrev GridRow {ι : Type*} (r : ι→ℕ) := Σ i, Fin (r i)
abbrev GridVar {ι : Type*} (b r : ι→ℕ) (d : ℕ) := Σ i,Fin (b i) × Fin (r i) × Fin d × Bool

def varAt {ι : Type*} {b r : ι→ℕ} {d : ℕ} (t : FlagSlots b) (a : Fin (r t.1)) (j : Fin d)
    (imag : Bool) : GridVar b r d := ⟨t.1,t.2,a,j,imag⟩

def rowOf {ι : Type*} {b r : ι→ℕ} {d : ℕ} (z : GridVar b r d) : GridRow r := ⟨z.1,z.2.2.1⟩

def phys {ι : Type*} {b r : ι→ℕ} {d : ℕ} (f : GridVar b r d→ℝ) (t : FlagSlots b) :
    Matrix (Fin (r t.1)) (Fin d) ℂ :=
  fun a j=>(f (varAt t a j false) : ℂ) + (f (varAt t a j true) : ℂ) * Complex.I

noncomputable def entryLine {v : Type*} (f : v→ℝ) (z w : v) : Polynomial ℂ := by
  classical exact if w=z then X else C (f w : ℂ)

theorem entryLine_eval {v : Type*} [DecidableEq v] (f : v→ℝ) (z w : v) (u : ℝ) :
    (entryLine f z w).eval (u:ℂ)=(Function.update f z u w : ℝ) := by
  classical
  by_cases hw : w=z <;> simp [entryLine,hw,Function.update_of_ne]

theorem entryLine_natDegree {v : Type*} (f : v→ℝ) (z w : v) (h : Prop) [Decidable h]
    (hw : w=z → h) : (entryLine f z w).natDegree≤ if h then 1 else 0 := by
  classical
  by_cases he : w=z
  · simp [entryLine,he,hw he]
  · simp [entryLine,he]

noncomputable def slotLine {ι : Type*} {b r : ι→ℕ} {d : ℕ}
    (f : GridVar b r d→ℝ) (z : GridVar b r d) (s : ℂ) (t : FlagSlots b) :
    Matrix (Fin (r t.1)) (Fin d) (Polynomial ℂ) :=
  fun a j=> entryLine f z (varAt t a j false) + C s * entryLine f z (varAt t a j true)

theorem slotLine_eval {ι : Type*} [DecidableEq ι] {b r : ι→ℕ} {d : ℕ}
    (f : GridVar b r d→ℝ) (z : GridVar b r d) (t : FlagSlots b) (u : ℝ) :
    atComplex (u:ℂ) (slotLine f z Complex.I t)=phys (Function.update f z u) t ∧
    atComplex (u:ℂ) (slotLine f z (-Complex.I) t).transpose=(phys (Function.update f z u) t)ᴴ := by
  constructor <;> ext a j <;>
    simp [atComplex,slotLine,phys,entryLine_eval,Matrix.conjTranspose_apply,mul_comm]

theorem slotLine_degree {ι : Type*} {b r : ι→ℕ} {d : ℕ}
    (f : GridVar b r d→ℝ) (z : GridVar b r d) (s : ℂ) (t : FlagSlots b)
    (a : Fin (r t.1)) (j : Fin d) (P : Prop) [Decidable P]
    (h : ∀ c,varAt t a j c=z → P) :
    ((slotLine f z s t) a j).natDegree≤ if P then 1 else 0 := by
  apply natDegree_add_le_of_degree_le
  · exact entryLine_natDegree _ _ _ P (h false)
  · exact (natDegree_C_mul_le ..).trans (entryLine_natDegree _ _ _ P (h true))

noncomputable def rowCost {ι : Type*} (r : ι→ℕ) (z : GridRow r)
    (c : CoeffCells (fun i=>Fin (r i))) : ℕ := by
  classical exact (if (⟨c.1,c.2.1⟩ : GridRow r)=z then 1 else 0) +
                  (if (⟨c.1,c.2.2⟩ : GridRow r)=z then 1 else 0)

theorem sum_rowCost {ι : Type*} [Fintype ι] (r : ι→ℕ) (z : GridRow r) :
    ∑ c,rowCost r z c=2*r z.1 := by
  classical
  obtain ⟨k,a⟩ := z
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · rw [Fintype.sum_prod_type]
    simp [rowCost,Finset.sum_add_distrib,two_mul,Finset.sum_ite_irrel]
  · intro i _ hik
    have hn (v : Fin (r i)) : (⟨i,v⟩ : GridRow r)≠⟨k,a⟩ :=
      fun e=>hik (congrArg Sigma.fst e)
    simp [rowCost,hn]
  · simp

theorem synthesis_column_degree {ι : Type*} [Fintype ι] {b r : ι→ℕ} {d : ℕ}
    (f : GridVar b r d→ℝ) (z : GridVar b r d) (x : Fin d×Fin d) (c : CoeffCells (fun i=>Fin (r i))) :
    ((flagSynthMat (r:=fun i=>Fin (r i)) b
      (fun t=>(slotLine f z (-Complex.I) t).transpose) (slotLine f z Complex.I)) x c).natDegree≤
         rowCost r (rowOf z) c := by
  classical
  unfold flagSynthMat
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro y _
  simp only [synthMat,Matrix.transpose_apply,repCells]
  by_cases he : flagCell y=c
  · subst c
    simp only [↓reduceIte,mul_one]
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply slotLine_degree
      intro k hk; exact congrArg rowOf hk
    · apply slotLine_degree
      intro k hk; exact congrArg rowOf hk
  · simp [he]

theorem stack_column_degree {ι : Type*} {b r : ι→ℕ} {d : ℕ}
    (f : GridVar b r d→ℝ) (z : GridVar b r d) (a : Σ t : FlagSlots b, Fin (r t.1)) (j : Fin d) :
    ((rowStack (slotLine f z Complex.I)) a j).natDegree ≤ if j=z.2.2.2.1 then 1 else 0 := by
  apply slotLine_degree
  intro k e; exact congrArg (fun z : GridVar b r d=>z.2.2.2.1) e

#print axioms synthesis_column_degree
#print axioms sum_rowCost
end RankClosure.Grid
