import RankClosureCramer

/-! Along a Hermitian-coordinate line each physical Kraus product column of the
Cramer numerator has degree at most 2N. Coefficient conjugation is only
specialized at real points, so the products are adjoints from one physical source. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix Polynomial
open RankClosure.Univariate
open scoped BigOperators Matrix

abbrev CayleyRow {ι : Type*} (b r : ι→ℕ) := Σ t : FlagSlots b,Fin (r t.1)
def unstack {ι n R : Type*} {b r : ι→ℕ} (W : Matrix (CayleyRow b r) n R) (t : FlagSlots b) :
    Matrix (Fin (r t.1)) n R := fun a j=>W ⟨t,a⟩ j

noncomputable def stackSynth {ι n : Type*} [Fintype ι] {b r : ι→ℕ}
    (W : Matrix (CayleyRow b r) n ℂ) := flagSynthMat (r:=fun i=>Fin (r i)) b
       (fun t=>(unstack W t)ᴴ) (unstack W)

theorem stackSynth_smul {ι n : Type*} [Fintype ι] {b r : ι→ℕ}
    (W : Matrix (CayleyRow b r) n ℂ) (c : ℂ) :
    stackSynth (c • W)=(star c*c) • stackSynth W := by
  classical
  ext x y
  unfold stackSynth; change _=(star c*c)*_
  simp only [flagSynthMat, Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [synthMat,Matrix.conjTranspose_apply,unstack,Matrix.smul_apply,smul_eq_mul,star_mul]
  ring

theorem injective_synthesis_smul {ι n : Type*} [Fintype ι] {b r : ι→ℕ}
    (W : Matrix (CayleyRow b r) n ℂ) {c : ℂ} (hc : c≠0) :
    Function.Injective (stackSynth (c • W)).mulVec↔Function.Injective (stackSynth W).mulVec := by
  rw [stackSynth_smul]
  constructor
  · intro h x y he; apply h; simp only [Matrix.smul_mulVec,he]
  · intro h x y he; apply h
    apply smul_right_injective (r:=star c*c) _ (mul_ne_zero (by simpa using hc) hc)
    simpa only [Matrix.smul_mulVec] using he

noncomputable def polyStackSynth {ι n : Type*} [Fintype ι] {b r : ι→ℕ}
    (W : Matrix (CayleyRow b r) n (Polynomial ℂ)) :=
    flagSynthMat (r:=fun i=>Fin (r i)) b
       (fun t=>(unstack W t).transpose.map (Polynomial.map (starRingEnd ℂ))) (unstack W)

theorem polyStackSynth_eval {ι n : Type*} [Fintype ι] {b r : ι→ℕ}
    (W : Matrix (CayleyRow b r) n (Polynomial ℂ)) (u : ℝ) :
    atComplex (u:ℂ) (polyStackSynth W)=stackSynth (atComplex (u:ℂ) W) := by
  change (flagSynthMat (r:=fun i=>Fin (r i)) b _ _).map (Polynomial.evalRingHom (u:ℂ))=_
  rw [flagSynthMat_map]; unfold stackSynth
  congr 1
  funext t
  ext j a
  simpa [unstack,atComplex,Matrix.conjTranspose_apply] using
    (Polynomial.eval_map_apply (p:= W ⟨t,a⟩ j) (starRingEnd ℂ) (u:ℂ))

theorem polyStackSynth_degree {ι n : Type*} [Fintype ι] {b r : ι→ℕ}
    (W : Matrix (CayleyRow b r) n (Polynomial ℂ)) (k : ℕ) (h : ∀ x j,(W x j).natDegree≤k)
    (x : n×n) (c : CoeffCells (fun i=>Fin (r i))) :
    ((polyStackSynth W) x c).natDegree≤2*k := by
  classical
  unfold polyStackSynth flagSynthMat
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro y _
  simp only [synthMat,Matrix.transpose_apply,repCells,Matrix.map_apply,unstack]
  by_cases he : flagCell y=c
  · simp only [he,↓reduceIte,mul_one,two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_map_le.trans (h _ _)) (h _ _))
  · simp [he]

#print axioms polyStackSynth_eval
#print axioms polyStackSynth_degree
end RankClosure.Grid
