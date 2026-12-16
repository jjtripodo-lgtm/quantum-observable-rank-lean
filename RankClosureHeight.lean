import RankClosureGaussianQ

/-! Integer components of Cramer's numerators and a deterministic elementary
height estimate. No conditioning or optimized Hadamard estimate is asserted. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix
open scoped BigOperators Matrix

def gaussianZ : Subring ℂ where
  carrier := {z | ∃ p q : ℤ,z.re=(p:ℝ) ∧ z.im=(q:ℝ)}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by
    rintro x y ⟨p,q,hp,hq⟩ ⟨s,t,hs,ht⟩
    exact ⟨p+s,q+t,by simp [hp,hq,hs,ht]⟩
  neg_mem' := by
    rintro x ⟨p,q,hp,hq⟩; exact ⟨-p,-q,by simp [hp,hq]⟩
  mul_mem' := by
    rintro x y ⟨p,q,hp,hq⟩ ⟨s,t,hs,ht⟩
    exact ⟨p*s-q*t,p*t+q*s,by simp [Complex.mul_re,Complex.mul_im,hp,hq,hs,ht]⟩

theorem det_gaussianZ {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    (hA : ∀ i j,A i j∈gaussianZ) : A.det∈gaussianZ := by
  let T : Matrix m m gaussianZ:=fun i j=>⟨_,hA i j⟩
  have h:=gaussianZ.subtype.map_det T
  have hh:T.map gaussianZ.subtype=A:=rfl
  rw [RingHom.mapMatrix_apply,hh] at h; exact h ▸ T.det.property

theorem det_norm_le_factorial {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    {B:ℝ} (hA : ∀ i j,‖A i j‖≤B) :
    ‖A.det‖≤((Fintype.card m).factorial:ℝ)*B^(Fintype.card m) := by
  classical
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm m, B^(Fintype.card m) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hprod : ‖∏ i,A (σ i) i‖≤B^(Fintype.card m) := by
        rw [norm_prod]
        simpa using Finset.prod_le_prod (s:=Finset.univ) (fun _ _=>norm_nonneg _) (fun i _=>hA (σ i) i)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
        simpa [h] using hprod
    _ = _ := by simp [Fintype.card_perm]

theorem skewReal_integer_norm {m:Type*} [LinearOrder m] (f:m×m→ℝ) (B:ℕ)
    (hf:∀ z,∃ k : Fin (B+1), f z=(k.val:ℝ)) (i j:m) :
    skewReal f i j∈gaussianZ ∧ ‖skewReal f i j‖≤2*(B:ℝ) := by
  have hI : Complex.I∈gaussianZ := ⟨0,1,by simp⟩
  have he (z:m×m) : (f z:ℂ)∈gaussianZ ∧ ‖(f z:ℂ)‖≤(B:ℝ) := by
    obtain ⟨k,hk⟩:=hf z
    have hkb:k.val≤B:=by omega
    rw [hk]; constructor
    · simp
    · simpa using (show (k.val:ℝ)≤(B:ℝ) by exact_mod_cast hkb)
  change Complex.I*hermEntries Complex.I _ i j∈gaussianZ ∧ ‖Complex.I*hermEntries Complex.I _ i j‖≤_
  rw [norm_mul,Complex.norm_I,one_mul]
  apply And.intro
  · apply gaussianZ.mul_mem hI; unfold hermEntries; split
    · exact (he _).1
    · split
      · exact gaussianZ.add_mem (he _).1 (gaussianZ.mul_mem (he _).1 hI)
      · exact gaussianZ.sub_mem (he _).1 (gaussianZ.mul_mem (he _).1 hI)
  · unfold hermEntries; split
    · exact (he _).2.trans (by have : (0:ℝ)≤(B:ℝ) := Nat.cast_nonneg B; linarith)
    · split
      · refine (norm_add_le ..).trans ?_
        rw [norm_mul,Complex.norm_I,mul_one]; linarith [(he (i,j)).2,(he (j,i)).2]
      · refine (norm_sub_le ..).trans ?_
        rw [norm_mul,Complex.norm_I,mul_one]; linarith [(he (i,j)).2,(he (j,i)).2]

#print axioms det_norm_le_factorial
#print axioms skewReal_integer_norm
end RankClosure.Grid
