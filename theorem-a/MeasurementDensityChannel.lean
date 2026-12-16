import MeasurementMinimumSettings
/-! Literal Schrödinger-channel correspondence. Positivity and unit trace
are hypotheses only on the tested states, never on the conclusions. -/
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.DensityChannel
open Transport ConeSeparation
variable {I O E : Type*} [Fintype I] [Fintype O] [Fintype E]
variable [DecidableEq I] [DecidableEq O]

def schrodinger (K:E → Matrix O I ℂ) (rho:Sq I) : Sq O := ∑ e,K e*rho*(K e)ᴴ

def transmitsStates (K:E → Matrix O I ℂ) : Prop :=
  ∃ J:Matrix I O ℂ,Jᴴ*J=1 ∧
    ∀ rho:Sq O,rho.PosSemidef → rho.trace=1 → schrodinger K (J*rho*Jᴴ)=rho

omit [DecidableEq I] [DecidableEq O] in
theorem encoded (K:E → Matrix O I ℂ) (J:Matrix I O ℂ) (rho:Sq O) :
    schrodinger K (J*rho*Jᴴ)=schrodinger (fun e=>K e*J) rho := by
  unfold schrodinger
  apply Finset.sum_congr rfl
  intro e _
  simp only [conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype O] [DecidableEq I] [DecidableEq O] in
theorem schr_smul (K:E → Matrix O I ℂ) (r:ℂ) (rho:Sq I) :
    schrodinger K (r • rho)=r • schrodinger K rho := by
  simp only [schrodinger,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

/-- Fixing every density matrix forces each individual Kraus matrix in
the *given* representation to be scalar. Basis projectors remove
offdiagonals; one additional full-support pure state synchronizes scalars. -/
theorem identity_kraus_scalar [Nonempty O] (L:E → Sq O)
    (h:∀ rho:Sq O,rho.PosSemidef → rho.trace=1 → schrodinger L rho=rho) :
    ∃ c:E → ℂ,∀ e,L e=c e • (1:Sq O) := by
  classical
  let v (i:O) : O → ℂ := fun j=>if j=i then 1 else 0
  let P (i:O) := vecMulVec (v i) (star (v i))
  have eqp (i:O) : schrodinger L (P i)=P i := by
    apply h _ (posSemidef_vecMulVec_self_star _)
    simp [v,Matrix.trace,Matrix.diag,vecMulVec_apply,apply_ite]
  have sv (e:E) (i:O) : L e *ᵥ v i = (L e).col i := by ext x; simp [v,mulVec,dotProduct,mul_ite]
  have diagonal' (e:E) (x i:O) (hne:x≠i) : L e x i=0 := by
    have eq:=congrArg (fun A:Sq O=>(A x x).re) (eqp i)
    simp only [schrodinger,Matrix.sum_apply,Complex.re_sum,P,mul_vecMulVec,vecMulVec_mul,
      ← star_mulVec,sv,vecMulVec_apply,Pi.star_apply,Matrix.col_apply] at eq
    have hq : ∑ e,Complex.normSq (L e x i)=0 := by
      simpa [v,hne,Complex.mul_conj] using eq
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun e _=>Complex.normSq_nonneg (L e x i))).mp hq e (Finset.mem_univ _))
  have diagL (e:E) : L e=diagonal (fun i=>L e i i) := by
    ext x y
    by_cases hn:x=y
    · subst y;simp
    · simp [diagonal_apply_ne _ hn,diagonal' e x y hn]
  let U : Sq O := vecMulVec (fun _=>1) (fun _=>1)
  have uPSD:U.PosSemidef := by
    have e : star (fun _:O=>(1:ℂ))=(fun _=>1) := by funext i; simp
    simpa only [e,U] using posSemidef_vecMulVec_self_star (fun _:O=>(1:ℂ))
  let t:ℝ:=(Fintype.card O:ℝ)⁻¹
  have ht:0<t:=by dsimp [t];positivity
  have htr : ((t:ℂ) • U).trace=1 := by
    simp [trace_smul,U,trace_vecMulVec,dotProduct,t,Complex.ofReal_inv,Fintype.card_ne_zero]
  have eqU:schrodinger L U=U := by
    have p:((t:ℂ) • U).PosSemidef:=uPSD.smul (by exact_mod_cast ht.le : 0≤(t:ℂ))
    have h1:=h _ p htr
    rw [schr_smul] at h1
    exact (smul_right_inj (by exact_mod_cast ht.ne' : (t:ℂ)≠0)).mp h1
  let r:O := Classical.arbitrary O
  have gram (i j:O) : ∑e,L e i i*star (L e j j)=1 := by
    have a:=congrFun (congrFun eqU i) j
    change (∑e,L e*U*(L e)ᴴ) i j=U i j at a
    rw [Matrix.sum_apply] at a
    have fn (e:E) : (L e*U*(L e)ᴴ) i j=L e i i*star (L e j j) := by
      conv_lhs => rw [diagL e]
      simp [U,vecMulVec_apply,mul_diagonal,diagonal_mul]
    simpa only [fn,U,vecMulVec_apply,one_mul] using a
  have gnorm (i:O) : ∑e,Complex.normSq (L e i i)=1 := by
    have a:=congrArg Complex.re (gram i i)
    simpa [Complex.re_sum,Complex.mul_conj] using a
  have constantdiag (e:E) (i:O) : L e i i = L e r r := by
    have gr:=congrArg Complex.re (gram i r)
    have zz:∑e,Complex.normSq (L e i i-L e r r)=0 := by
      simp only [Complex.normSq_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,gnorm]
      simp only [Complex.re_sum,Complex.one_re] at gr
      change 1+1-2*(∑e,(L e i i*star (L e r r)).re)=0
      rw [gr];norm_num
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun e _=>Complex.normSq_nonneg (L e i i-L e r r))).mp zz e (Finset.mem_univ _)))
  refine ⟨fun e=>L e r r,fun e=>?_⟩
  ext x y
  by_cases he:x=y
  · subst y;simpa using constantdiag e x
  · simp [he,diagonal' e x y he]

theorem fullCode_iff_transmitsStates [Nonempty O] (K:E → Matrix O I ℂ) (hu:unitalKraus K) :
    fullCode K ↔ transmitsStates K := by
  refine ⟨?_,?_⟩
  · intro hc
    obtain ⟨J,c,hJ,hK⟩:=(fullCode_matrix K).mp hc
    refine ⟨J,hJ,fun rho _ _=>?_⟩
    rw [encoded]
    let m:ℂ:=∑e,c e*star (c e)
    have eval (A:Sq O) : schrodinger (fun e=>K e*J) A=m • A := by
      simp [schrodinger,hK,m,smul_smul,Finset.sum_smul,mul_comm]
    have un : (∑e,(K e*J)ᴴ*(K e*J))=1 := by
      have p:=hu
      change pullback K 1=1 at p
      rw [pullback_matrix] at p
      calc
        _ = Jᴴ*(∑e,(K e)ᴴ*(1:Sq O)*K e)*J := by simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
        _ = _ := by rw [p,Matrix.mul_one,hJ]
    have un' : m • (1:Sq O)=1 := by
      simpa [hK,m,smul_smul,Finset.sum_smul,mul_comm] using un
    rw [eval,show m • rho=(m • (1:Sq O))*rho by simp,un',Matrix.one_mul]
  · rintro ⟨J,hJ,h⟩
    simp_rw [encoded] at h
    obtain ⟨c,hc⟩:=identity_kraus_scalar (fun e=>K e*J) h
    exact (fullCode_matrix K).mpr ⟨J,c,hJ,hc⟩

#print axioms identity_kraus_scalar
#print axioms fullCode_iff_transmitsStates
end QuantumPublicationTargets.DensityChannel
