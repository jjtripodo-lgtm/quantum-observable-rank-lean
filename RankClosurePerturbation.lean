module
public import RankClosureMinimalGram

@[expose] public section

/-! Converse of physical extremality: a separating family is necessary,
not merely sufficient.  All perturbations use a single real step size. -/

namespace RankClosure
open Matrix
open scoped Matrix ComplexOrder BigOperators

theorem scalar_bounds_for_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (h : A.IsHermitian) (c : ℝ)
    (hc : ∀ j, |h.eigenvalues j| ≤ c) :
    (c • (1 : Matrix n n ℂ) + A).PosSemidef ∧
    (c • (1 : Matrix n n ℂ) - A).PosSemidef := by
  classical
  let U := h.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  have ha : A = f (diagonal (fun j => (h.eigenvalues j : ℂ))) := h.spectral_theorem
  have hid : c • (1 : Matrix n n ℂ) = f (diagonal (fun _ => (c:ℂ))) := by
    have hdiag : diagonal (fun _ : n => (c:ℂ)) = (c:ℂ) • (1 : Matrix n n ℂ) := by
      ext i j
      by_cases h' : i=j
      · subst j; simp
      · simp [h']
    rw [hdiag, map_smul, map_one]
    ext i j
    simp [Complex.real_smul]
  have hx (v : n → ℂ) (hv : ∀ j, 0 ≤ v j) : (f (diagonal v)).PosSemidef := by
    have hp := Matrix.PosSemidef.diagonal hv
    exact hp.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  constructor
  · rw [ha,hid,← map_add,diagonal_add]
    apply hx; intro j
    change (0:ℂ) ≤ (c:ℂ) + (h.eigenvalues j:ℂ)
    rw [← Complex.ofReal_add, Complex.zero_le_real]
    linarith [(abs_le.mp (hc j)).1]
  · rw [ha,hid,← map_sub,diagonal_sub]
    apply hx; intro j
    change (0:ℂ) ≤ (c:ℂ) - (h.eigenvalues j:ℂ)
    rw [← Complex.ofReal_sub, Complex.zero_le_real]
    linarith [(abs_le.mp (hc j)).2]

theorem simultaneous_hermitian_step {ι : Type*} [Fintype ι]
    {r : ι → Type*} [∀ i,Fintype (r i)] [∀ i, DecidableEq (r i)]
    (H : ∀ i, Matrix (r i) (r i) ℂ) (hh : ∀ i, (H i).IsHermitian) :
    ∃ e : ℝ, 0<e ∧ ∀ i, (1+ e • H i).PosSemidef ∧ (1-e • H i).PosSemidef := by
  classical
  let N (i:ι) := ∑ j, |(hh i).eigenvalues j|
  let c : ℝ := 1+∑ i, N i
  have hn (i:ι) : 0≤N i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcp : 0<c := by dsimp [c]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hn i)]
  refine ⟨c⁻¹,inv_pos.mpr hcp,?_⟩
  intro i
  have hbound (j:r i) : |(hh i).eigenvalues j| ≤ c := by
    have hj : |(hh i).eigenvalues j| ≤ N i :=
      Finset.single_le_sum (fun k _ => abs_nonneg ((hh i).eigenvalues k)) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ i)
    dsimp [c]; linarith
  obtain ⟨hp,hm⟩ := scalar_bounds_for_hermitian _ (hh i) c hbound
  exact ⟨by simpa [smul_add,smul_smul,hcp.ne'] using hp.smul (inv_nonneg.mpr hcp.le),
    by simpa [smul_sub,smul_smul,hcp.ne'] using hm.smul (inv_nonneg.mpr hcp.le)⟩

theorem hermitian_relation_vanishes_of_extreme {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {r : ι → Type*} [∀ i,Fintype (r i)] [∀ i,DecidableEq (r i)]
    (K : ∀ i, Matrix (r i) n ℂ) (hR : ∀ i, ∃ R : Matrix n (r i) ℂ, K i * R = 1)
    (he : (fun i => (K i)ᴴ*K i) ∈ (povmSet ι n).extremePoints ℝ)
    (H : ∀ i, Matrix (r i) (r i) ℂ) (hh : ∀ i, (H i).IsHermitian)
    (hz : ∑ i, (K i)ᴴ * H i * K i=0) : H=0 := by
  classical
  obtain ⟨e,hepos,hpm⟩ := simultaneous_hermitian_step H hh
  let E (i:ι) := (K i)ᴴ*K i
  let D (i:ι) := (K i)ᴴ * H i * K i
  let X (i:ι) := E i + e • D i
  let Y (i:ι) := E i - e • D i
  obtain ⟨hne,hext⟩ := mem_extremePoints_iff_left.mp he
  have hx : X ∈ povmSet ι n := by
    refine ⟨fun i => ?_,?_⟩
    · simpa [X,E,D,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] using
        ((hpm i).1.conjTranspose_mul_mul_same (K i))
    · change ∑ i, (E i + e • D i)=1
      rw [Finset.sum_add_distrib,← Finset.smul_sum]
      change (∑ i, (K i)ᴴ*K i)+ e • (∑ i, (K i)ᴴ*H i*K i)=1
      rw [hz,smul_zero,add_zero]; exact hne.2
  have hy : Y ∈ povmSet ι n := by
    refine ⟨fun i => ?_,?_⟩
    · simpa [Y,E,D,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using
        ((hpm i).2.conjTranspose_mul_mul_same (K i))
    · change ∑ i, (E i - e • D i)=1
      rw [Finset.sum_sub_distrib,← Finset.smul_sum]
      change (∑ i, (K i)ᴴ*K i)- e • (∑ i, (K i)ᴴ*H i*K i)=1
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


/-- A genuine extreme point has independent *complex* products, not only
independent Hermitian perturbations. The real and imaginary relations are
tested through honest common-epsilon positive POVMs. -/
theorem product_injective_of_extremal {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {r : ι → Type*} [∀ i,Fintype (r i)] [∀ i,DecidableEq (r i)]
    (K : ∀ i, Matrix (r i) n ℂ) (hR : ∀ i, ∃ R : Matrix n (r i) ℂ, K i * R = 1)
    (he : (fun i => (K i)ᴴ*K i) ∈ (povmSet ι n).extremePoints ℝ) :
    Function.Injective (fun H : ∀ i, Matrix (r i) (r i) ℂ => ∑ i, (K i)ᴴ*H i*K i) := by
  classical
  have vanishes (Z : ∀ i, Matrix (r i) (r i) ℂ) (hz : ∑ i, (K i)ᴴ*Z i*K i=0) : Z=0 := by
    have hz' : ∑ i, (K i)ᴴ*(Z i)ᴴ*K i=0 := by
      have hm := congrArg Matrix.conjTranspose hz
      simpa only [conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
        Matrix.mul_assoc,conjTranspose_zero] using hm
    have hp := hermitian_relation_vanishes_of_extreme K hR he (fun i => Z i + (Z i)ᴴ)
      (fun i => by change _ᴴ=_; simp [add_comm])
      (by simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib,hz,hz',add_zero])
    have hm := hermitian_relation_vanishes_of_extreme K hR he (fun i => Complex.I • (Z i - (Z i)ᴴ))
      (fun i => by change _ᴴ=_; simp [conjTranspose_smul,  smul_sub]; abel)
      (by simp only [Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,Matrix.mul_sub,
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

#print axioms scalar_bounds_for_hermitian
#print axioms simultaneous_hermitian_step
#print axioms hermitian_relation_vanishes_of_extreme
#print axioms product_injective_of_extremal
end RankClosure
