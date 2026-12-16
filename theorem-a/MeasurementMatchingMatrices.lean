import MeasurementExposedRadial
/-! Real two-diagonal matrices on an explicit involutive matching. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.MatchingMatrices
open Transport ConeSeparation
variable {V U : Type*} [Fintype V] [DecidableEq V]

def band (f : V→V) (a b : V→ℝ) : Sq V := fun i j =>
  (if i=j then (a i:ℂ) else 0)+(if f i=j then (b i:ℂ) else 0)

theorem row (f : V→V) (a b) (H : Matrix V U ℂ) (i j) :
    (band f a b * H) i j = (a i:ℂ) * H i j + (b i:ℂ)*H (f i) j := by
  simp [band,Matrix.mul_apply,add_mul,Finset.sum_add_distrib,ite_mul]

theorem action (f : V→V) (a b) (v : V→ℂ) (i) :
    ((band f a b) *ᵥ v) i = (a i:ℂ)*v i+(b i:ℂ)*v (f i) := by
  simp [band,mulVec,dotProduct,add_mul,Finset.sum_add_distrib,ite_mul]

omit [Fintype V] in
theorem herm (f : V→V) (hf : Function.Involutive f) (a b : V→ℝ)
    (hb : ∀ i,b (f i)=b i) : (band f a b).IsHermitian := by
  ext i j
  have iff' : f j=i ↔ f i=j := ⟨fun h => by rw [← h,hf],fun h => by rw [← h,hf]⟩
  by_cases e : i=j
  · subst j
    by_cases h : f i=i <;> simp [band,h]
  · by_cases h : f i=j
    · have eq := hb i
      rw [h] at eq
      simp [band,e,Ne.symm e,h,iff'.mpr h,eq]
    · have hne : f j ≠ i := fun hh => h (iff'.mp hh)
      simp [band,e,Ne.symm e,h,hne]

theorem product (f : V→V) (hf : Function.Involutive f) (a b c d : V→ℝ) :
    band f a b * band f c d =
      band f (fun i => a i*c i+b i*d (f i)) (fun i => a i*d i+b i*c (f i)) := by
  ext i j
  rw [row]
  simp only [band,hf i,Complex.ofReal_add,Complex.ofReal_mul]
  split_ifs <;> ring

omit [Fintype V] in
theorem band_zero_iff (f : V→V) (a b : V→ℝ)
    (h : ∀ i, a i=1 ∧ b i=0) : band f a b=1 := by
  ext i j
  simp [band,(h i).1,(h i).2,Matrix.one_apply]

theorem reflection (f : V→V) (hf : Function.Involutive f) (a b : V→ℝ)
    (ha : ∀ i,a i^2 + b i^2 =1) (hb : ∀ i,b (f i)=b i)
    (hc : ∀ i,b i=0 ∨ a (f i)= -a i) : band f a b * band f a b=1 := by
  rw [product f hf]
  apply band_zero_iff
  intro i
  rw [hb]
  exact ⟨by simpa [pow_two] using ha i,by rcases hc i with h|h <;> simp [h,mul_comm]⟩

theorem baseline_ineq (r : ℝ) (x y : ℂ) :
    0 ≤ |r| *(Complex.normSq x + Complex.normSq y)/2 + r*((star x)*y).re := by
  by_cases hr : 0≤r
  · rw [abs_of_nonneg hr]
    have h := mul_nonneg hr (Complex.normSq_nonneg (x+y))
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im] at h ⊢
    simp [Complex.mul_re] 
    nlinarith
  · have hh := mul_nonneg (neg_nonneg.mpr (le_of_not_ge hr)) (Complex.normSq_nonneg (x-y))
    rw [abs_of_nonpos (le_of_not_ge hr)]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hh ⊢
    simp [Complex.mul_re]
    nlinarith

/-- A matching-specific Gershgorin inequality with no eigenvalue oracle. -/
theorem dominant (f : V ≃ V) (hf : Function.Involutive f) (a b : V→ℝ) (hb : ∀ i,b (f i)=b i)
    (ha : ∀ i, |b i|≤a i) : (band f a b).PosSemidef := by
  apply (positive_iff_psd _).1
  apply (positive_iff _).2
  refine ⟨herm f hf a b hb,fun x => ?_⟩
  have h (i : V) : 0 ≤ ((a i-|b i|)*Complex.normSq (x i))+
    (|b i| *(Complex.normSq (x i)+Complex.normSq (x (f i)))/2+
    b i*(star (x i)*x (f i)).re) := add_nonneg (mul_nonneg (sub_nonneg.mpr (ha i)) (Complex.normSq_nonneg _))
      (baseline_ineq _ _ _)
  have hm : ∑ i, |b i| *Complex.normSq (x (f i)) = ∑ i, |b i| *Complex.normSq (x i) := by
    conv_lhs => enter [2,i]; rw [← hb i]
    exact Equiv.sum_comp f (fun i => |b i| *Complex.normSq (x i))
  have h' := Finset.sum_nonneg (fun i (_:i∈Finset.univ) => h i)
  have hs (i:V) : ((a i-|b i|)*Complex.normSq (x i))+
    (|b i| *(Complex.normSq (x i)+Complex.normSq (x (f i)))/2+
    b i*(star (x i)*x (f i)).re) = a i*Complex.normSq (x i)+b i*(star (x i)*x (f i)).re +
    (|b i| *Complex.normSq (x (f i))-|b i| *Complex.normSq (x i))/2 := by ring
  simp_rw [hs] at h'
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,hm,sub_self,zero_div,add_zero] at h'
  unfold dotProduct
  rw [Complex.re_sum]
  apply le_trans h' (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  rw [action]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

#print axioms reflection
#print axioms dominant
end QuantumPublicationTargets.MatchingMatrices
