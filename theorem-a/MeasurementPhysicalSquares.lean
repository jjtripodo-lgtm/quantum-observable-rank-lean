import MeasurementCHSHLimit
/-! Exact CHSH equality as a sum of squares on each physical Kraus slice. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.PhysicalSquares
open TraceDual Transport
variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]

noncomputable def hs (R : Matrix V U ℂ) : ℝ := (Rᴴ*R).trace.re

theorem hs_nonnegative (R : Matrix V U ℂ) : 0 ≤ hs R :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self R).trace_nonneg).1

theorem hs_zero (R : Matrix V U ℂ) : hs R = 0 ↔ R = 0 := by
  constructor
  · intro hr
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    exact Complex.ext hr ((Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self R).trace_nonneg).2.symm)
  · rintro rfl
    simp [hs]

theorem hs_plus (R D : Matrix V U ℂ) (w : ℝ) :
    hs (R + w • D) = hs R + 2*w*(Rᴴ*D).trace.re + w^2*hs D := by
  have h : (Dᴴ*R).trace.re = (Rᴴ*D).trace.re := by
    have h := congrArg Complex.re (trace_conjTranspose (Rᴴ*D))
    simpa using h
  simp [hs,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,h]
  ring

theorem hs_conjugate {L : Sq V} (hl : L.IsHermitian) (R : Matrix V U ℂ) :
    hs (L*R) = (Rᴴ*(L*L)*R).trace.re := by
  simp only [hs,conjTranspose_mul,hl.eq,Matrix.mul_assoc]

theorem hs_right {L : Sq U} (hl : L.IsHermitian) (R : Matrix V U ℂ) :
    hs (R*L) = ((L*L)*(Rᴴ*R)).trace.re := by
  unfold hs
  rw [conjTranspose_mul,hl.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem cross {L : Sq V} (hl : L.IsHermitian) (R : Matrix V U ℂ) (S : Sq U) :
    ((L*R)ᴴ*(R*S)).trace.re = pairing S (Rᴴ*L*R) := by
  unfold pairing
  rw [conjTranspose_mul,hl.eq,← Matrix.mul_assoc,trace_mul_comm]

theorem sign_square [DecidableEq U] {S T : Sq U} (hs2 : S*S=1) (ht2 : T*T=1) :
    (S+T)*(S+T)+(S-T)*(S-T) = (4 : Sq U) := by
  noncomm_ring [hs2,ht2]
  norm_num [zsmul_eq_mul,nsmul_eq_mul]

/-- Exact rectangular identity on individual Kraus slices; no interchange
of operators from different slices, no commutative hypothesis. -/
theorem slice_squares [DecidableEq U] [DecidableEq V] (R : Matrix V U ℂ)
    {P L M : Sq V} (hp : P.IsHermitian) (hp2 : P*P=P)
    (hl : L.IsHermitian) (hl2 : L*L=P) (hm : M.IsHermitian) (hm2 : M*M=P)
    {S T : Sq U} (hS : S.IsHermitian) (hs2 : S*S=1) (hT : T.IsHermitian) (ht2 : T*T=1)
    (w : ℝ) (hw : w^2=1/2) :
    hs (L*R + w • (R*(S+T))) + hs (M*R + w • (R*(S-T))) + 2*hs ((1-P)*R)
      = 4*hs R + 2*w*(pairing (S+T) (Rᴴ*L*R) + pairing (S-T) (Rᴴ*M*R)) := by
  have comp : ((1:Sq V)-P)*(1-P) = 1-P := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hp2,sub_self,sub_zero]
  have q := congrArg (fun C : Sq U => (C*(Rᴴ*R)).trace.re) (sign_square hs2 ht2)
  change (((S+T)*(S+T)+(S-T)*(S-T))*(Rᴴ*R)).trace.re = _ at q
  rw [Matrix.add_mul,trace_add,Complex.add_re] at q
  have q4 : (((4 : Sq U)*(Rᴴ*R)).trace.re) = 4*hs R := by
    have h4 : (4:Sq U) = (4:ℝ) • (1:Sq U) := by
      change (4:Sq U) = ((4:ℕ):ℝ) • (1:Sq U)
      rw [Nat.cast_smul_eq_nsmul]
      norm_num [nsmul_eq_mul]
    rw [h4,Matrix.smul_mul,Matrix.one_mul,trace_smul]
    simp [hs]
  rw [q4] at q
  rw [hs_plus,hs_plus,cross hl,cross hm,hs_conjugate hl,hs_conjugate hm,
    hs_conjugate (isHermitian_one.sub hp),hs_right (hS.add hT),hs_right (hS.sub hT),comp,hl2,hm2]
  have ctrace : (Rᴴ*(1-P)*R).trace.re = (Rᴴ*R).trace.re - (Rᴴ*P*R).trace.re := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,trace_sub,Complex.sub_re]
  rw [ctrace,hw]
  change _ = 4*(Rᴴ*R).trace.re+_
  dsimp only [hs] at q
  linarith [q]

#print axioms slice_squares
end QuantumPublicationTargets.PhysicalSquares
