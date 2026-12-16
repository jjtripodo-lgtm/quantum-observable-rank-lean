import MeasurementSupportComplement
import MeasurementCodeExtraction
/-! A dimension-independent, inverse-free zero-slack criterion for exposed
binary compatibility experiments. The rank test concerns only explicit
output-side matrices and arbitrary vectors, not channels or codes. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.ExposedSystem
open TraceDual SupportComplement MatrixSeparator BoundaryDual CodeExtraction Transport

variable {V U E : Type*} [Fintype V] [Fintype U] [Fintype E] {k : ℕ}

def separatingRows (P : (Fin k→Bool)→Sq V) : Prop :=
  ∀ z : Fin k → (V→ℂ), (∀ s, (P s) *ᵥ (signSum s z)=0) → ∀ i, z i=0

def scalarCommutant [DecidableEq V] (C : Fin k→Sq V) : Prop :=
  ∀ B : Sq V, (∀ i, C i*B=B*C i) → ∃ t:ℂ, B=t • (1:Sq V)

omit [Fintype V] in
theorem signed_mul_left (A : Matrix V U ℂ) (s : Fin k→Bool) (H : Fin k→Sq U) :
    A * signSum s H = signSum s (fun i => A * H i) := by
  unfold signSum
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> simp [signed]

omit [Fintype U] in
theorem signed_mul_right (C : Fin k→Sq V) (R : Matrix V U ℂ) (s) :
    signSum s C * R = signSum s (fun i => C i*R) := by
  unfold signSum
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> simp [signed]

theorem signSum_sub {N : Type*} [AddCommGroup N] (s : Fin k→Bool) (D F : Fin k→N) :
    signSum s (fun i => D i-F i) = signSum s D - signSum s F := by
  unfold signSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> simp [signed,sub_eq_add_neg,add_comm]

omit [Fintype U] in
theorem separate_columns {P : (Fin k→Bool)→Sq V} (sep : separatingRows P)
    (D : Fin k → Matrix V U ℂ) (kill : ∀ s, P s * signSum s D=0) : ∀ i, D i=0 := by
  intro i
  ext x y
  let z : Fin k → (V→ℂ) := fun j t => D j t y
  have eq (s) : signSum s z = (signSum s D).col y := by
    funext t
    simp only [Matrix.col_apply,signSum,Finset.sum_apply,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    cases s j <;> simp [signed,z]
  have ha (s) : (P s)*ᵥ(signSum s z) = 0 := by
    rw [eq]
    exact congrArg (fun H : Matrix V U ℂ => H.col y) (kill s)
  exact congrFun (sep z ha i) x

theorem intertwiners (C : Fin k→Sq V) (P : (Fin k→Bool)→Sq V)
    (pe : ∀ s, P s*signSum s C= -P s) (sep : separatingRows P)
    (R : Matrix V U ℂ) (h : Price k U)
    (kill : ∀ s, P s*R*signPrice h s=0) :
    ∀ i, C i*R*h.1=R*h.2 i := by
  let D i := C i*R*h.1-R*h.2 i
  have hp (s) : P s*signSum s D=0 := by
    dsimp only [D]
    rw [signSum_sub,← signed_mul_left]
    have v : signSum s (fun i => C i*R*h.1) = signSum s C*R*h.1 := by
      unfold signSum
      rw [Matrix.sum_mul,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      cases s j <;> simp [signed]
    rw [v,Matrix.mul_sub]
    have e : P s*(signSum s C*R*h.1) = -(P s*R*h.1) := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pe,Matrix.neg_mul,Matrix.neg_mul]
    rw [e,← Matrix.mul_assoc]
    have hh := kill s
    change P s*R*(h.1+signSum s h.2)=0 at hh
    rw [Matrix.mul_add] at hh
    rw [← neg_add',hh,neg_zero]
  exact fun i => sub_eq_zero.mp (separate_columns sep D hp i)

theorem weighted_cross (C : Fin k→Sq V) (hc : ∀ i,(C i).IsHermitian)
    (h : Price k U) (hf : feasible h) (R F : Matrix V U ℂ)
    (r : ∀ i, C i*R*h.1=R*h.2 i) (f : ∀ i, C i*F*h.1=F*h.2 i) :
    ∀ i, C i*(R*h.1*Fᴴ) = (R*h.1*Fᴴ)*C i := by
  intro i
  have fa := congrArg Matrix.conjTranspose (f i)
  simp only [conjTranspose_mul,(hc i).eq,hf.1.eq,(hf.2.1 i).eq] at fa
  calc
    _ = (C i*R*h.1)*Fᴴ := by simp only [Matrix.mul_assoc]
    _ = R*(h.2 i*Fᴴ) := by rw [r,Matrix.mul_assoc]
    _ = _ := by rw [← fa];simp only [Matrix.mul_assoc]

/-- Recover the full base channel once its weighted Kraus cross products
are all scalar in one common invertible output gauge. -/
theorem code_of_scalar_cross [DecidableEq U] [DecidableEq V] (K : E→Matrix V U ℂ)
    (hu : unitalKraus K) (Q : Sq V) (hi : IsUnit Q.det) (D : Sq U)
    (hd : D.PosSemidef) (hn : D≠0)
    (sc : ∀ e f, ∃ c:ℂ,(Q*K e)*D*(Q*K f)ᴴ=c • (1:Sq V)) :
    fullCode K := by
  classical
  let H := CFC.sqrt D
  have hh : H.IsHermitian := (CFC.sqrt_nonneg D).posSemidef.isHermitian
  have h2 : H*H=D := by simpa only [sq] using CFC.sq_sqrt D hd.nonneg
  choose c he using sc
  obtain ⟨f,hf⟩ : ∃ f, c f f≠0 := by
    by_contra! hz
    have hk (e : E) : K e*H=0 := by
      have h := he e e
      rw [hz,zero_smul] at h
      have heq : (Q*(K e*H))*(Q*(K e*H))ᴴ=0 := by
        simpa only [← h2,conjTranspose_mul,hh.eq,Matrix.mul_assoc] using h
      have h0 := Matrix.self_mul_conjTranspose_eq_zero.mp heq
      have ha := congrArg (fun C : Matrix V U ℂ => Q⁻¹*C) h0
      simpa only [← Matrix.mul_assoc,Q.nonsing_inv_mul hi,Matrix.one_mul,Matrix.mul_zero] using ha
    have hU : ∑ e, (K e)ᴴ*K e=(1:Sq U) := by
      simpa only [unitalKraus,pullback_matrix,Matrix.mul_one] using hu
    have he := congrArg (fun C => C*H) hU
    simp only [Matrix.sum_mul,Matrix.mul_assoc,hk,Matrix.mul_zero,Finset.sum_const_zero,Matrix.one_mul] at he
    apply hn
    rw [← h2,← he,Matrix.zero_mul]
  have hc : (fun e => c e f)≠0 := fun hh => hf (congrFun hh f)
  apply normalize_code K hu (D*(Q*K f)ᴴ*Q) (fun e => c e f) hc
  intro e
  have hr := congrArg (fun B : Sq V => Q⁻¹*B*Q) (he e f)
  calc
    _ = Q⁻¹*((Q*K e)*D*(Q*K f)ᴴ)*Q := by
      have hq : Q⁻¹*(Q*K e)=K e := by rw [← Matrix.mul_assoc,Q.nonsing_inv_mul hi,Matrix.one_mul]
      rw [← Matrix.mul_assoc Q⁻¹,← Matrix.mul_assoc Q⁻¹,hq]
      simp only [Matrix.mul_assoc]
    _ = _ := by simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Q.nonsing_inv_mul hi] using hr

#print axioms separate_columns
#print axioms intertwiners
#print axioms code_of_scalar_cross
end QuantumPublicationTargets.ExposedSystem
