import RankClosureCayleyChart
import RankClosureHermitianGrid

/-! Polynomial Cramer numerators of the Cayley isometry, including a uniform
single-coordinate degree bound. Denominators never vanish on real Hermitian coordinates. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix Polynomial
open RankClosure.Univariate
open scoped BigOperators Matrix

def cramerMat {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix m m R) (B : Matrix m n R) : Matrix m n R := fun i j=>(A.updateCol i (fun a=>B a j)).det

theorem cramerMat_map {R S m n : Type*} [CommRing R] [CommRing S] [Fintype m] [DecidableEq m]
    (φ : R→+*S) (A : Matrix m m R) (B : Matrix m n R) :
    (cramerMat A B).map φ=cramerMat (A.map φ) (B.map φ) := by
  ext i j
  change φ ((A.updateCol i (fun a=>B a j)).det)=_
  rw [φ.map_det,RingHom.mapMatrix_apply,Matrix.map_updateCol]
  rfl

theorem cramerMat_is_scale {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (ha : IsUnit A.det) :
    cramerMat A B=A.det • (A⁻¹*B) := by
  ext i j
  have hh := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A (fun a=>B a j) ha) i
  exact hh.symm

noncomputable def cayleyNum {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (D : Matrix m m R) (J : Matrix m n R) := cramerMat (1-D) ((1+D)*J)

theorem cayleyNum_eq {m n : Type*} [Fintype m] [DecidableEq m]
    (D : Matrix m m ℂ) (hD : Dᴴ= -D) (J : Matrix m n ℂ) :
    cayleyNum D J=(1-D).det • cayleyStack D J := cramerMat_is_scale _ _ (skew_denom_unit _ hD)

theorem cayleyNum_map {R S m n : Type*} [CommRing R] [CommRing S] [Fintype m] [DecidableEq m]
    (φ : R→+*S) (D : Matrix m m R) (J : Matrix m n R) :
    (cayleyNum D J).map φ=cayleyNum (D.map φ) (J.map φ) := by
  have hs : (1-D).map φ=1-D.map φ := by
    ext i j; by_cases h:i=j <;> simp [h]
  have ha : (1+D).map φ=1+D.map φ := by
    ext i j; by_cases h:i=j <;> simp [h]
  simp only [cayleyNum,cramerMat_map,Matrix.map_mul,hs,ha]

theorem cayleyNumLine_degree {m n : Type*} [Fintype m] [LinearOrder m] (J : Matrix m n ℂ)
    (f : m×m→ℝ) (z : m×m) (a : m) (j : n) :
    ((cayleyNum (skewLine f z) (J.map C)) a j).natDegree≤Fintype.card m := by
  let D:=skewLine f z
  have hone (x y : m) : ((1 : Matrix m m (Polynomial ℂ)) x y).natDegree≤1 := by
    by_cases h:x=y <;> simp [Matrix.one_apply,h]
  have hplus (x y : m) : ((1+D) x y).natDegree≤1 :=
    natDegree_add_le_of_degree_le (hone _ _) (skewLine_degree f z (x,y))
  have hminus (x y : m) : ((1-D) x y).natDegree≤1 :=
    natDegree_sub_le_of_le (hone _ _) (skewLine_degree f z (x,y))
  let Q : Matrix m n (Polynomial ℂ) := (1+D)*(J.map C)
  have hq (x : m) : (Q x j).natDegree≤1 := by
    dsimp only [Q]
    rw [Matrix.mul_apply]
    apply natDegree_sum_le_of_forall_le
    intro y _
    exact (natDegree_mul_C_le _ _).trans (hplus x y)
  let P := (1-D).updateCol a (fun x=>Q x j)
  have hp (x y : m) : (P x y).natDegree≤1 := by
    dsimp only [P]; rw [Matrix.updateCol_apply]; split
    · exact hq _
    · exact hminus _ _
  change P.det.natDegree≤Fintype.card m
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
    degree_det_columns P (fun _=>1) hp

theorem cayleyNumLine_eval {m n : Type*} [Fintype m] [LinearOrder m] (J : Matrix m n ℂ)
    (f : m×m→ℝ) (z : m×m) (u : ℝ) :
    atComplex (u:ℂ) (cayleyNum (skewLine f z) (J.map C))=cayleyNum (skewReal (Function.update f z u)) J := by
  change (cayleyNum _ _).map (Polynomial.evalRingHom (u:ℂ))=_
  rw [cayleyNum_map]
  exact congrArg₂ cayleyNum (skewLine_eval f z u) (evalCmat J u)

#print axioms cayleyNum_eq
#print axioms cayleyNumLine_degree
end RankClosure.Grid
