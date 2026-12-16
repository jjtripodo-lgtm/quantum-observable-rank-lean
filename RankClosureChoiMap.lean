module
public import RankClosureFlagClassification

@[expose] public section

/-! Finite Choi isomorphism using genuine complex-linear matrix maps.
Complete positivity quantifies over every finite ancilla, not over a Choi proxy. -/

namespace RankClosure
open Matrix
open scoped BigOperators Matrix ComplexOrder
abbrev QMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev QMap (d b : ℕ) := QMat d →ₗ[ℂ] QMat b
abbrev ChoiMat (d b : ℕ) := Matrix (Fin b × Fin d) (Fin b × Fin d) ℂ

def choiOf {d b : ℕ} (Φ : QMap d b) : ChoiMat d b :=
  fun p q => Φ (Matrix.single p.2 q.2 1) p.1 q.1

def fromChoi {d b : ℕ} (E : ChoiMat d b) : QMap d b where
  toFun A := ∑ x,∑ y,A x y • E.submatrix (fun t=>(t,x)) (fun s=>(s,y))
  map_add' A B := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.smul_sum,smul_smul]

theorem choiOf_fromChoi {d b : ℕ} (E : ChoiMat d b) : choiOf (fromChoi E) = E := by
  ext ⟨t,x⟩ ⟨s,y⟩
  simp [choiOf,fromChoi,Matrix.single_apply,Matrix.sum_apply,
    Finset.sum_ite_irrel,ite_and]
  rw [Finset.sum_eq_single x]
  · simp [Matrix.submatrix_apply]
  · intro c _ hc; simp [Ne.symm hc]
  · simp

theorem fromChoi_choiOf {d b : ℕ} (Φ : QMap d b) : fromChoi (choiOf Φ) = Φ := by
  ext1 A
  change (∑ x,∑ y,A x y • (choiOf Φ).submatrix (fun t=>(t,x)) (fun s=>(s,y)))=Φ A
  conv_rhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  change A x y • Φ (Matrix.single x y 1) = Φ (Matrix.single x y (A x y))
  rw [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

def choiEquiv (d b : ℕ) : QMap d b ≃ₗ[ℂ] ChoiMat d b where
  toFun := choiOf
  invFun := fromChoi
  left_inv := fromChoi_choiOf
  right_inv := choiOf_fromChoi
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def amplification {d b : ℕ} (k : ℕ) (Φ : QMap d b)
    (A : Matrix (Fin k×Fin d) (Fin k×Fin d) ℂ) : Matrix (Fin k×Fin b) (Fin k×Fin b) ℂ :=
  fun p q=> Φ (A.submatrix (fun x=>(p.1,x)) (fun y=>(q.1,y))) p.2 q.2

def completelyPositive {d b : ℕ} (Φ : QMap d b) : Prop :=
  ∀ (k : ℕ) (A : Matrix (Fin k×Fin d) (Fin k×Fin d) ℂ), A.PosSemidef → (amplification k Φ A).PosSemidef

theorem choi_pos_of_completelyPositive {d b : ℕ} (Φ : QMap d b) (h : completelyPositive Φ) :
    (choiOf Φ).PosSemidef := by
  let v : Fin d×Fin d → ℂ := fun p => if p.1=p.2 then 1 else 0
  let A := Matrix.vecMulVec v (star v)
  have hA : A.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hB := (h d A hA).submatrix (fun p : Fin b×Fin d => (p.2,p.1))
  have hs (x y : Fin d) : A.submatrix (fun u=>(x,u)) (fun w=>(y,w)) = Matrix.single x y 1 := by
    ext u w
    by_cases hxu : x=u <;> by_cases hyw : y=w <;>
      simp [A,v,Matrix.submatrix_apply,Matrix.vecMulVec,hxu,hyw]
  convert hB using 1
  ext p q; simp [choiOf,Matrix.submatrix_apply,amplification,hs]
#print axioms choiEquiv
#print axioms choi_pos_of_completelyPositive
end RankClosure
