import MeasurementMatchingMatrices
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.MatchingMatrices
open Transport ConeSeparation
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem band_add (f:V→V) (a b c d : V→ℝ) :
    band f a b+band f c d=band f (fun i=>a i+c i) (fun i=>b i+d i) := by
  ext i j; simp only [Matrix.add_apply,band,Complex.ofReal_add];split_ifs <;> ring
omit [Fintype V] in
theorem band_neg (f:V→V) (a b : V→ℝ) :
    -(band f a b)=band f (fun i=> -a i) (fun i=> -b i) := by
  ext i j; simp only [Matrix.neg_apply,band,Complex.ofReal_neg];split_ifs <;> ring
omit [Fintype V] in
theorem band_diag (f:V→V) (a : V→ℝ) : diagonal (fun i=>(a i:ℂ))=band f a 0 := by
  ext i j; simp [band,diagonal_apply]
omit [Fintype V] in
theorem band_one (f:V→V) : (1:Sq V) = band f 1 0 := by
  ext i j; simp [band,Matrix.one_apply]

theorem local_quadratic (a b c:ℝ) (ha:0≤a) (hc:0≤c) (hm:b^2≤a*c) (x y:ℂ) :
    0≤a*Complex.normSq x+c*Complex.normSq y+2*b*(star x*y).re := by
  by_cases hh:a=0
  · have hb : b=0 := by nlinarith [sq_nonneg b]
    simp [hh,hb,mul_nonneg hc (Complex.normSq_nonneg y)]
  · have h1 := Complex.normSq_nonneg ((a:ℂ)*x+(b:ℂ)*y)
    have h2 := mul_nonneg (sub_nonneg.mpr hm) (Complex.normSq_nonneg y)
    have id : a*(a*Complex.normSq x+c*Complex.normSq y+2*b*(star x*y).re) =
        Complex.normSq ((a:ℂ)*x+(b:ℂ)*y)+(a*c-b^2)*Complex.normSq y := by
      simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
    exact nonneg_of_mul_nonneg_right (by rw [id]; linarith) (lt_of_le_of_ne ha (Ne.symm hh))

/-- Exact 2×2 principal-minor test along a disjoint matching (including fixed points). -/
theorem localPSD (f : V≃V) (hf : Function.Involutive f) (a b : V→ℝ)
    (hb:∀ i,b (f i)=b i) (ha:∀ i,0≤a i) (hm:∀ i,b i^2≤a i*a (f i)) :
    (band f a b).PosSemidef := by
  apply (positive_iff_psd _).1
  apply (positive_iff _).2
  refine ⟨herm f hf a b hb,fun x => ?_⟩
  have h := Finset.sum_nonneg (s:=Finset.univ)
    (fun i (_:i∈Finset.univ) => local_quadratic (a i) (b i) (a (f i)) (ha i) (ha _) (hm i) (x i) (x (f i)))
  have hh : ∑ i,a (f i)*Complex.normSq (x (f i))=∑ i,a i*Complex.normSq (x i) :=
    Equiv.sum_comp f (fun i=>a i*Complex.normSq (x i))
  simp only [Finset.sum_add_distrib] at h
  rw [hh] at h
  have h2 : ∑ i,2*b i*(star (x i)*x (f i)).re=2*∑ i,b i*(star (x i)*x (f i)).re := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros;ring
  rw [h2] at h
  have h3 : 0≤∑ i,(a i*Complex.normSq (x i)+b i*(star (x i)*x (f i)).re) := by
    rw [Finset.sum_add_distrib];linarith
  unfold dotProduct
  rw [Complex.re_sum]
  apply le_trans h3 (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  rw [action]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

#print axioms localPSD
end QuantumPublicationTargets.MatchingMatrices
