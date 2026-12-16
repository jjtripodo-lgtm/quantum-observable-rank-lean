import MeasurementKrausRigidity
/-! Logical Pauli two-plane and scalar extraction for all cross-environment blocks. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.LogicalQubit
open TraceDual PhysicalSquares Transport PairNormalization
def sx : Sq (Fin 2) := !![0,1;1,0]
def sz : Sq (Fin 2) := !![1,0;0,-1]

theorem pauli_laws :
    sx.IsHermitian ∧ sz.IsHermitian ∧ sx*sx=1 ∧ sz*sz=1 ∧ sx*sz+sz*sx=0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [sx,sz,Matrix.mul_apply,Fin.sum_univ_two]

theorem pauli_commutant (B : Sq (Fin 2)) (hx : sx*B=B*sx) (hz : sz*B=B*sz) :
    B = B 0 0 • (1 : Sq (Fin 2)) := by
  have e0 := congrFun (congrFun hx 0) 1
  have e1 := congrFun (congrFun hz 0) 1
  have e2 := congrFun (congrFun hz 1) 0
  simp [sx,sz,Matrix.mul_apply,Fin.sum_univ_two] at e0 e1 e2
  have b01 : B 0 1 = 0 := by linear_combination (norm := ring) (1/2:ℂ) * e1
  have b10 : B 1 0 = 0 := by linear_combination (norm := ring) -(1/2:ℂ) * e2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e0,b01,b10]

variable {U V E : Type*} [Fintype V] [Fintype U]
def lift (X : Matrix V (Fin 2) ℂ) (B : Sq (Fin 2)) : Sq V := X*B*Xᴴ

omit [Fintype V] in
theorem lift_herm (X : Matrix V (Fin 2) ℂ) {B : Sq (Fin 2)} (hb : B.IsHermitian) :
    (lift X B).IsHermitian := by
  change (X*B*Xᴴ)ᴴ=X*B*Xᴴ
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,hb.eq,Matrix.mul_assoc]

theorem lift_mul (X : Matrix V (Fin 2) ℂ) (hx : Xᴴ*X=1) (B D) :
    lift X B * lift X D = lift X (B*D) := by
  unfold lift
  calc
    _ = X*(B*(Xᴴ*X)*D)*Xᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hx,Matrix.mul_one]

theorem commutant_from_intertwiners (X : Matrix V (Fin 2) ℂ) (hx : Xᴴ*X=1)
    (R F : Matrix V U ℂ) (S T : Sq U) (hS : S.IsHermitian) (hT : T.IsHermitian)
    (pR : (X*Xᴴ)*R=R)
    (xR : lift X sx *R=R*S) (xF : lift X sx *F=F*S)
    (zR : lift X sz *R=R*T) (zF : lift X sz *F=F*T) :
    ∃ c : ℂ, R*Fᴴ*X = c • X := by
  let B := Xᴴ*R*Fᴴ*X
  have c1 (A : Sq (Fin 2)) (H : Sq U) (hh : H.IsHermitian) (ha : A.IsHermitian)
      (r : lift X A * R = R*H) (f : lift X A * F = F*H) :
      A*B=B*A := by
    have fa := congrArg Matrix.conjTranspose f
    simp only [conjTranspose_mul,(lift_herm X ha).eq,hh.eq] at fa
    have comm : lift X A*(R*Fᴴ) = (R*Fᴴ)*lift X A := by
      calc
        _ = (lift X A*R)*Fᴴ := (Matrix.mul_assoc ..).symm
        _ = R*(Fᴴ*lift X A) := by rw [r,Matrix.mul_assoc,fa]
        _ = _ := (Matrix.mul_assoc ..).symm
    have he := congrArg (fun D => Xᴴ*D*X) comm
    have l : Xᴴ*lift X A=A*Xᴴ := by simp only [lift,← Matrix.mul_assoc,hx,Matrix.one_mul]
    have rr : lift X A*X=X*A := by simp only [lift,Matrix.mul_assoc,hx,Matrix.mul_one]
    calc
      _ = (Xᴴ*lift X A)*(R*Fᴴ)*X := by rw [l];simp only [B,Matrix.mul_assoc]
      _ = Xᴴ*(R*Fᴴ)*(lift X A*X) := by simpa only [Matrix.mul_assoc] using he
      _ = _ := by rw [rr];simp only [B,Matrix.mul_assoc]
  have hB := pauli_commutant B (c1 sx S hS pauli_laws.1 xR xF)
    (c1 sz T hT pauli_laws.2.1 zR zF)
  refine ⟨B 0 0,?_⟩
  calc
    _ = X*B := by
      calc
        _ = ((X*Xᴴ)*R)*Fᴴ*X := by rw [pR]
        _ = _ := by simp only [B,Matrix.mul_assoc]
    _ = _ := by nth_rw 1 [hB];rw [Matrix.mul_smul,Matrix.mul_one]

/-- Nonzero diagonal Kraus slice guarantees at least one nonzero scalar. -/
theorem nonzero_scalar (X : Matrix V (Fin 2) ℂ) (F : Matrix V U ℂ) (hf : F≠0)
    (pF : X*Xᴴ*F=F) {c:ℂ} (hc : F*Fᴴ*X=c • X) : c≠0 := by
  intro h
  rw [h,zero_smul] at hc
  have fa := congrArg Matrix.conjTranspose pF
  simp only [conjTranspose_mul,conjTranspose_conjTranspose] at fa
  have e : F*Fᴴ=0 := by
    calc
      _ = (F*Fᴴ*X)*Xᴴ := by
        rw [Matrix.mul_assoc (F*Fᴴ), Matrix.mul_assoc F, fa]
      _ = _ := by rw [hc,Matrix.zero_mul]
  exact hf (Matrix.self_mul_conjTranspose_eq_zero.mp e)

#print axioms pauli_laws
#print axioms pauli_commutant
#print axioms commutant_from_intertwiners
#print axioms nonzero_scalar
end QuantumPublicationTargets.LogicalQubit
