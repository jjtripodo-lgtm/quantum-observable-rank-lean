import RankClosureBounded

/-! A single Cayley chart meets every admissible Kraus profile.  The interpolation
works directly on the isometric stack without assuming a unitary completion. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix Polynomial
open RankClosure.Univariate
open scoped Matrix BigOperators ComplexOrder

theorem skew_denom_unit {m : Type*} [Fintype m] [DecidableEq m]
    (D : Matrix m m ℂ) (hD : Dᴴ = -D) : IsUnit (1-D).det := by
  have hh : (1-D)ᴴ*(1-D)=1+Dᴴ*D := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,hD]
    noncomm_ring
  have hp := (Matrix.PosDef.one : (1 : Matrix m m ℂ).PosDef).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self D)
  rw [← hh] at hp
  have hh := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  rw [Matrix.det_mul] at hh
  exact isUnit_of_mul_isUnit_right hh

noncomputable def cayleyStack {m n : Type*} [Fintype m] [DecidableEq m] (D : Matrix m m ℂ) (J : Matrix m n ℂ) :=
  (1-D)⁻¹*((1+D)*J)

theorem cayleyStack_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (D : Matrix m m ℂ) (hD : Dᴴ= -D) (J : Matrix m n ℂ) (hJ : Jᴴ*J=1) :
    (cayleyStack D J)ᴴ*cayleyStack D J=1 := by
  let P : Matrix m m ℂ := 1-D
  let Q : Matrix m m ℂ := 1+D
  have hn : IsUnit P.det := skew_denom_unit D hD
  have hpn : Pᴴ=Q := by simp [P,Q,hD]
  have hqp : Qᴴ=P := by rw [←hpn,Matrix.conjTranspose_conjTranspose]
  have hp : IsUnit Q.det := by rw [←hpn,Matrix.det_conjTranspose]; exact hn.star
  have hcomm : P*Q=Q*P := by dsimp only [P,Q]; noncomm_ring
  have h1 : P*P⁻¹=1 := Matrix.mul_nonsing_inv P hn
  have h2 : P⁻¹*P=1 := Matrix.nonsing_inv_mul P hn
  have h3 : Q⁻¹*Q=1 := Matrix.nonsing_inv_mul Q hp
  have hc : P⁻¹*Q=Q*P⁻¹ := by
    calc
      _ = P⁻¹*(Q*(P*P⁻¹)) := by rw [h1,Matrix.mul_one]
      _ = ((P⁻¹*P)*Q)*P⁻¹ := by simp only [Matrix.mul_assoc]; rw [←Matrix.mul_assoc Q P,←hcomm,Matrix.mul_assoc P Q]
      _ = _ := by rw [h2,Matrix.one_mul]
  let U := P⁻¹*Q
  have hU : Uᴴ*U=1 := by
    have hadj : Uᴴ=Q⁻¹*P := by
      change (P⁻¹*Q)ᴴ=_
      rw [hc,Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv,hpn,hqp]
    rw [hadj]
    change (Q⁻¹*P)*(P⁻¹*Q)=_
    rw [Matrix.mul_assoc,←Matrix.mul_assoc P,h1,Matrix.one_mul,h3]
  change (P⁻¹*(Q*J))ᴴ*(P⁻¹*(Q*J))=_
  rw [←Matrix.mul_assoc P⁻¹ Q J]
  change (U*J)ᴴ*(U*J)=_
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul,hJ]

/-- Solve D X=Y with skew-adjoint D, from an arbitrary left inverse. -/
theorem exists_skew_extension {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X Y : Matrix m n ℂ) (R : Matrix n m ℂ) (hR : R*X=1)
    (h : (Yᴴ*X)ᴴ= -(Yᴴ*X)) :
    ∃ D : Matrix m m ℂ,Dᴴ= -D ∧ D*X=Y := by
  let B := Y*R
  let Q := Rᴴ*(Yᴴ*X)*R
  have hQ : Qᴴ= -Q := by
    simp only [Q,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    have h' : Xᴴ*Y = -(Yᴴ*X) := by simpa using h
    rw [h']; simp [Matrix.mul_assoc]
  refine ⟨B-Bᴴ+Q,?_,?_⟩
  · simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,hQ]
    abel
  · simp [B,Q,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,hR,Matrix.conjTranspose_mul]

theorem phase_denom (n : ℕ) : (n:ℂ)-Complex.I≠0 := by
  intro h; have hi := congrArg Complex.im h; simp at hi
noncomputable def ratPhase (n : ℕ) : ℂ := ((n:ℂ)+Complex.I)/((n:ℂ)-Complex.I)

theorem ratPhase_injective : Function.Injective ratPhase := by
  intro a b he
  dsimp [ratPhase] at he
  have hh := (div_eq_div_iff (phase_denom a) (phase_denom b)).mp he
  have im := congrArg Complex.im hh
  simp [Complex.mul_im] at im
  exact_mod_cast (show (a:ℝ)=(b:ℝ) by linarith)

theorem ratPhase_unit (n : ℕ) : star (ratPhase n)*ratPhase n=1 := by
  have hp : (n:ℂ)+Complex.I≠0 := by
    intro h; have hi:=congrArg Complex.im h; simp at hi
  simp only [ratPhase,star_div₀,star_sub,star_add,star_natCast,Complex.star_def,Complex.conj_I,sub_neg_eq_add]
  rw [←sub_eq_add_neg]
  field_simp [phase_denom n,hp]

#print axioms cayleyStack_isometry
#print axioms exists_skew_extension
end RankClosure.Grid
