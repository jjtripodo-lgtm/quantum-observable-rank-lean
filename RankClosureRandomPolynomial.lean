import RankClosureCayleySynthesis
import Mathlib.Algebra.MvPolynomial.CommRing

/-! All real coordinates of a normalized physical Kraus stack share a single
total-degree ≤2NS polynomial rank test. Formal conjugation fixes variables. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix MvPolynomial
open scoped BigOperators Matrix

theorem mvd_sum_le {v a:Type*} (s:Finset a) (f:a→MvPolynomial v ℂ) (B:ℕ)
    (hf:∀ i∈s,(f i).totalDegree≤B) : (∑ i∈s,f i).totalDegree≤B :=
  (totalDegree_finsetSum s f).trans (Finset.sup_le hf)

theorem mvd_det_le {v m:Type*} [Fintype m] [DecidableEq m] (A:Matrix m m (MvPolynomial v ℂ))
    (B:ℕ) (hf:∀ x y,(A x y).totalDegree≤B) : A.det.totalDegree≤Fintype.card m*B := by
  classical
  rw [Matrix.det_apply']
  apply mvd_sum_le
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
    simp only [h,Units.val_one,Units.val_neg,Int.cast_one,Int.cast_neg,one_mul,neg_mul,
      totalDegree_neg] <;>
    exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum (fun x _=>hf (σ x) x)).trans_eq (by simp))

noncomputable def skewMv {v m:Type*} [LinearOrder m] (k:m×m→v) : Matrix m m (MvPolynomial v ℂ) :=
  (C Complex.I : MvPolynomial v ℂ) • hermEntries (C Complex.I) (fun z=>X (k z))

theorem skewMv_eval {v m:Type*} [LinearOrder m] (k:m×m→v) (f:v→ℝ) :
    (skewMv k).map (eval (fun x=>(f x:ℂ)))=skewReal (f ∘ k) := by
  ext x y;by_cases h:x=y <;>by_cases h':x<y <;>
    simp [skewMv,skewReal,hermReal,hermEntries,Matrix.smul_apply,smul_eq_mul,h,h']

theorem skewMv_degree {v m:Type*} [LinearOrder m] (k:m×m→v) (a b:m) :
    ((skewMv k) a b).totalDegree≤1 := by
  apply (totalDegree_mul ..).trans
  simp only [totalDegree_C,zero_add]
  unfold hermEntries
  split
  · simp
  · split
    · apply (totalDegree_add ..).trans; simp
      exact (totalDegree_mul ..).trans (by simp)
    · apply (totalDegree_sub ..).trans; simp
      exact (totalDegree_mul ..).trans (by simp)

theorem cayleyMv_degree {v m n:Type*} [Fintype m] [LinearOrder m] (k:m×m→v) (J:Matrix m n ℂ)
    (i:m) (j:n) : ((cayleyNum (skewMv k) (J.map C)) i j).totalDegree≤Fintype.card m := by
  let D:=skewMv k
  have hi (x y:m) : ((1:Matrix m m (MvPolynomial v ℂ)) x y).totalDegree=0 := by
    by_cases h:x=y <;>simp [Matrix.one_apply,h]
  have ha (x y:m) : ((1+D) x y).totalDegree≤1 := (totalDegree_add ..).trans <| max_le ((hi ..).le.trans (by omega)) (skewMv_degree k x y)
  have hs (x y:m) : ((1-D) x y).totalDegree≤1 := (totalDegree_sub ..).trans <| max_le ((hi ..).le.trans (by omega)) (skewMv_degree k x y)
  let Q:Matrix m n (MvPolynomial v ℂ):=(1+D)*J.map C
  have hq (x:m) : (Q x j).totalDegree≤1 := by
    dsimp only [Q];rw [Matrix.mul_apply];apply mvd_sum_le;intro y _
    exact (totalDegree_mul ..).trans (by simpa using ha x y)
  let P:=(1-D).updateCol i (fun x=>Q x j)
  have hp (x y:m) : (P x y).totalDegree≤1 := by
    dsimp only [P];rw [Matrix.updateCol_apply];split
    · exact hq _
    · exact hs _ _
  change P.det.totalDegree≤Fintype.card m
  simpa using mvd_det_le P 1 hp

noncomputable def mvStackSynth {v ι n:Type*} [Fintype ι] {b r:ι→ℕ}
    (W:Matrix (CayleyRow b r) n (MvPolynomial v ℂ)) :=
  flagSynthMat (r:=fun i=>Fin (r i)) b
    (fun t=>(unstack W t).transpose.map (MvPolynomial.map (starRingEnd ℂ))) (unstack W)

theorem mvStackSynth_eval {v ι n:Type*} [Fintype ι] {b r:ι→ℕ}
    (W:Matrix (CayleyRow b r) n (MvPolynomial v ℂ)) (f:v→ℝ) :
    (mvStackSynth W).map (eval (fun x=>(f x:ℂ))) = stackSynth (W.map (eval (fun x=>(f x:ℂ)))) := by
  unfold mvStackSynth stackSynth;rw [flagSynthMat_map];congr 1
  funext t;ext j a
  let g (x:v):ℂ:=f x
  have hg:(starRingEnd ℂ) ∘ g=g:=by funext x;simp [g]
  have h := MvPolynomial.map_eval (starRingEnd ℂ) g (W ⟨t,a⟩ j)
  rw [hg] at h
  exact h.symm

theorem mvStackSynth_degree {v ι n:Type*} [Fintype ι] {b r:ι→ℕ}
    (W:Matrix (CayleyRow b r) n (MvPolynomial v ℂ)) (B:ℕ) (hf:∀ x j,(W x j).totalDegree≤B)
    (x:n×n) (c:CoeffCells (fun i=>Fin (r i))) : ((mvStackSynth W) x c).totalDegree≤2*B := by
  classical
  unfold mvStackSynth flagSynthMat;rw [Matrix.mul_apply];apply mvd_sum_le;intro y _
  simp only [synthMat,Matrix.transpose_apply,repCells,Matrix.map_apply,unstack]
  by_cases h:flagCell y=c
  · simp only [h,↓reduceIte,mul_one,two_mul]
    apply (totalDegree_mul ..).trans
    apply Nat.add_le_add _ (hf _ _)
    change ((MvPolynomial.map (starRingEnd ℂ) _).support.sup _)≤_
    rw [support_map_of_injective _ (starRingEnd ℂ).injective]
    exact hf _ _
  · simp [h]

#print axioms cayleyMv_degree
#print axioms mvStackSynth_eval
#print axioms mvStackSynth_degree
end RankClosure.Grid
