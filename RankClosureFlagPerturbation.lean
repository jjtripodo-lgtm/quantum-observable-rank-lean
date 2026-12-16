module
public import RankClosureFlagChoi

@[expose] public section

/-! Converse extremality of the full Choi set by common PSD perturbation. -/

namespace RankClosure
open Matrix
open scoped Matrix ComplexOrder BigOperators

def slotFrame {R ι n : Type*} {r : ι→Type*} (b : ι→ℕ)
    (F : ∀ i,Matrix (r i) (Fin (b i)×n) R) (t : FlagSlots b) :
    Matrix (r t.1) n R := fun a x=>F t.1 a (t.2,x)

theorem traceOutput_add {o n : Type*} [Fintype o] (A B : Matrix (o×n) (o×n) ℂ) :
    traceOutput (A+B) = traceOutput A + traceOutput B := by ext; simp [traceOutput,Finset.sum_add_distrib]
theorem traceOutput_sub {o n : Type*} [Fintype o] (A B : Matrix (o×n) (o×n) ℂ) :
    traceOutput (A-B) = traceOutput A - traceOutput B := by ext; simp [traceOutput,Finset.sum_sub_distrib]
theorem traceOutput_real_smul {o n : Type*} [Fintype o] (c:ℝ) (A : Matrix (o×n) (o×n) ℂ) :
    traceOutput (c•A) = c•traceOutput A := by ext; simp [traceOutput,Finset.smul_sum]

theorem flag_hermitian_relation_vanishes {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {r : ι → Type*} [∀ i,Fintype (r i)] [∀ i,DecidableEq (r i)]
    (b : ι→ℕ) (K : ∀ i, Matrix (r i) (Fin (b i)×n) ℂ) (hR : ∀ i, ∃ R : Matrix (Fin (b i)×n) (r i) ℂ, K i * R = 1)
    (he : (fun i => (K i)ᴴ*K i) ∈ (choiSet b n).extremePoints ℝ)
    (H : ∀ i, Matrix (r i) (r i) ℂ) (hh : ∀ i, (H i).IsHermitian)
    (hz : ∑ i,traceOutput ((K i)ᴴ * H i * K i)=0) : H=0 := by
  classical
  obtain ⟨e,hepos,hpm⟩ := simultaneous_hermitian_step H hh
  let E (i:ι) := (K i)ᴴ*K i
  let D (i:ι) := (K i)ᴴ * H i * K i
  let X (i:ι) : Matrix (Fin (b i)×n) (Fin (b i)×n) ℂ := E i + e • D i
  let Y (i:ι) : Matrix (Fin (b i)×n) (Fin (b i)×n) ℂ := E i - e • D i
  obtain ⟨hne,hext⟩ := mem_extremePoints_iff_left.mp he
  have hx : X ∈ choiSet b n := by
    refine ⟨fun i => ?_,?_⟩
    · simpa [X,E,D,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] using
        ((hpm i).1.conjTranspose_mul_mul_same (K i))
    · change ∑ i,traceOutput (E i + e • D i)=1
      simp only [traceOutput_add,traceOutput_real_smul]
      rw [Finset.sum_add_distrib,← Finset.smul_sum]
      change (∑ i, traceOutput ((K i)ᴴ*K i))+ e • (∑ i, traceOutput ((K i)ᴴ*H i*K i))=1
      rw [hz,smul_zero,add_zero]; exact hne.2
  have hy : Y ∈ choiSet b n := by
    refine ⟨fun i => ?_,?_⟩
    · simpa [Y,E,D,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using
        ((hpm i).2.conjTranspose_mul_mul_same (K i))
    · change ∑ i,traceOutput (E i - e • D i)=1
      simp only [traceOutput_sub,traceOutput_real_smul]
      rw [Finset.sum_sub_distrib,← Finset.smul_sum]
      change (∑ i, traceOutput ((K i)ᴴ*K i))- e • (∑ i, traceOutput ((K i)ᴴ*H i*K i))=1
      rw [hz,smul_zero,sub_zero]; exact hne.2
  have hmid : E ∈ openSegment ℝ X Y := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    change (1/2:ℝ) • (E i + e • D i) + (1/2:ℝ) • (E i - e • D i) = E i
    rw [smul_add,smul_sub]
    abel_nf
    module
  have hxe : X=E := hext X hx Y hy hmid
  funext i
  have hv : e • D i=0 := by
    apply add_left_cancel (a:=E i)
    simpa only [add_zero] using congrFun hxe i
  have hv' : D i=0 := (smul_eq_zero.mp hv).resolve_left hepos.ne'
  obtain ⟨R,hr⟩ := hR i
  calc H i = (K i*R)ᴴ*H i*(K i*R) := by rw [hr]; simp
       _ = Rᴴ*(D i)*R := by simp only [D,conjTranspose_mul, Matrix.mul_assoc]
       _ = 0 := by rw [hv',Matrix.mul_zero,Matrix.zero_mul]


theorem flag_product_injective_of_extreme {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {r : ι → Type*} [∀ i,Fintype (r i)] [∀ i,DecidableEq (r i)]
    (b : ι→ℕ) (F : ∀ i, Matrix (r i) (Fin (b i)×n) ℂ) (hR : ∀ i, ∃ R : Matrix (Fin (b i)×n) (r i) ℂ, F i * R = 1)
    (he : (fun i => (F i)ᴴ*F i) ∈ (choiSet b n).extremePoints ℝ) :
    Function.Injective (fun H : ∀ i, Matrix (r i) (r i) ℂ => ∑ t, (slotFrame b F t)ᴴ*H t.1*slotFrame b F t) := by
  classical
  let K := slotFrame b F
  have vanishes (Z : ∀ i, Matrix (r i) (r i) ℂ) (hz : ∑ t, (K t)ᴴ*Z t.1*K t=0) : Z=0 := by
    have hz' : ∑ t, (K t)ᴴ*(Z t.1)ᴴ*K t=0 := by
      have hm := congrArg Matrix.conjTranspose hz
      simpa only [conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
        Matrix.mul_assoc,conjTranspose_zero] using hm
    have hp := flag_hermitian_relation_vanishes b F hR he (fun i => Z i + (Z i)ᴴ)
      (fun i => by change _ᴴ=_; simp [add_comm])
      (by change (∑ i,traceOutput ((tagFrame b K i)ᴴ*_ *tagFrame b K i))=0
          rw [traceOutput_tag_sandwich]
          simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib,hz,hz',add_zero])
    have hm := flag_hermitian_relation_vanishes b F hR he (fun i => Complex.I • (Z i - (Z i)ᴴ))
      (fun i => by change _ᴴ=_; simp [conjTranspose_smul,  smul_sub]; abel)
      (by change (∑ i,traceOutput ((tagFrame b K i)ᴴ*_ *tagFrame b K i))=0
          rw [traceOutput_tag_sandwich]
          simp only [Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,Matrix.mul_sub,
        Matrix.sub_mul,Finset.sum_sub_distrib,hz,hz',sub_self,smul_zero])
    funext i
    have h1 := congrFun hp i
    have h2 := congrFun hm i
    change Z i + (Z i)ᴴ=0 at h1
    change Complex.I • (Z i - (Z i)ᴴ)=0 at h2
    have h3 := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left Complex.I_ne_zero)
    rw [←h3] at h1
    ext j k
    have h := congrArg (fun M : Matrix (r i) (r i) ℂ => M j k) h1
    simp only [Matrix.add_apply,Matrix.zero_apply] at h
    change Z i j k=0
    linear_combination h / 2
  intro P Q hpq
  apply sub_eq_zero.mp
  apply vanishes
  simpa only [Pi.sub_apply,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using hpq


#print axioms flag_hermitian_relation_vanishes
#print axioms flag_product_injective_of_extreme
end RankClosure
