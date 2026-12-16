import RankClosureHeight

/-! An explicit polynomial-bit height envelope for Cayley matrices. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix
open scoped BigOperators Matrix

theorem cayley_num_den_height {m n:Type*} [Fintype m] [LinearOrder m] (e : n ↪ m)
    (f:m×m→ℝ) (B:ℕ) (hf:∀ z,∃ k:Fin (B+1), f z=(k.val:ℝ)) :
    let D:=skewReal f
    let J:=coordinateStack e
    let H : ℕ:=(Fintype.card m).factorial*(1+2*B)^Fintype.card m
    (1-D).det≠0 ∧ (1-D).det∈gaussianZ ∧ ‖(1-D).det‖≤(H:ℝ) ∧
    ∀ i j,cayleyNum D J i j∈gaussianZ ∧ ‖cayleyNum D J i j‖≤(H:ℝ) := by
  dsimp only
  let D:=skewReal f
  let J:=coordinateStack e
  have hIJ (i j:m) : (1 : Matrix m m ℂ) i j∈gaussianZ ∧ ‖(1 : Matrix m m ℂ) i j‖≤1 := by
    by_cases h:i=j <;>simp [Matrix.one_apply,h]
  have hsum (x y:m) : (1+D) x y∈gaussianZ ∧ ‖(1+D) x y‖≤1+2*(B:ℝ) := by
    exact ⟨gaussianZ.add_mem (hIJ _ _).1 (skewReal_integer_norm f B hf _ _).1,
      (norm_add_le _ _).trans (add_le_add (hIJ _ _).2 (skewReal_integer_norm f B hf _ _).2)⟩
  have hsub (x y:m) : (1-D) x y∈gaussianZ ∧ ‖(1-D) x y‖≤1+2*(B:ℝ) := by
    exact ⟨gaussianZ.sub_mem (hIJ _ _).1 (skewReal_integer_norm f B hf _ _).1,
      (norm_sub_le _ _).trans (add_le_add (hIJ _ _).2 (skewReal_integer_norm f B hf _ _).2)⟩
  have hq (i:m) (j:n) : (((1+D)*J : Matrix m n ℂ) i j)=(1+D) i (e j) := by
    simp [J,coordinateStack,Matrix.mul_apply]
  refine ⟨(skew_denom_unit _ (skewReal_skew f)).ne_zero,
     det_gaussianZ _ (fun i j=>(hsub i j).1),?_,?_⟩
  · simpa using det_norm_le_factorial (1-D) (fun i j=>(hsub i j).2)
  · intro i j
    let T:=(1-D).updateCol i (fun x=>(((1+D)*J : Matrix m n ℂ) x j))
    have ht (x y:m) : T x y∈gaussianZ ∧ ‖T x y‖≤1+2*(B:ℝ) := by
      dsimp only [T]; rw [Matrix.updateCol_apply]; split
      · rw [hq]; exact hsum _ _
      · exact hsub _ _
    refine ⟨det_gaussianZ T (fun x y=>(ht x y).1),?_⟩
    change ‖T.det‖≤_
    simpa using det_norm_le_factorial T (fun x y=>(ht x y).2)

theorem rationalize_gaussian_ratio (a z : ℂ) (ha:a∈gaussianZ) (hz:z∈gaussianZ) (hne:z≠0)
    (H : ℕ) (haH:‖a‖≤(H:ℝ)) (hzH:‖z‖≤(H:ℝ)) :
    ∃ p q t : ℤ,Complex.normSq z=(t:ℝ) ∧ 0<t ∧ |p|≤(H:ℤ)^2 ∧ |q|≤(H:ℤ)^2 ∧ t≤(H:ℤ)^2 ∧
       (a/z).re=(p:ℝ)/(t:ℝ) ∧ (a/z).im=(q:ℝ)/(t:ℝ) := by
  obtain ⟨x,y,hx,hy⟩ := ha
  obtain ⟨u,v,hu,hv⟩ := hz
  let p := x*u+y*v; let q:=y*u-x*v; let t:=u*u+v*v
  have hzn : Complex.normSq z=(t:ℝ) := by simp [t,Complex.normSq_apply,hu,hv]
  have hpos : 0<t := by
    have hh:=Complex.normSq_pos.mpr hne
    rw [hzn] at hh; exact_mod_cast hh
  have hmag : ‖a*star z‖≤(H:ℝ)^2 := by
    rw [norm_mul,norm_star,pow_two]; exact mul_le_mul haH hzH (norm_nonneg _) (Nat.cast_nonneg _)
  have hp : (a*star z).re=(p:ℝ) := by simp [Complex.mul_re,hx,hy,hu,hv,p]
  have hq : (a*star z).im=(q:ℝ) := by simp [Complex.mul_im,hx,hy,hu,hv,q]; ring
  have hpa: |p|≤(H:ℤ)^2 := by
    have hh:=(Complex.abs_re_le_norm _).trans hmag; rw [hp] at hh; exact_mod_cast hh
  have hqa: |q|≤(H:ℤ)^2 := by
    have hh:=(Complex.abs_im_le_norm _).trans hmag; rw [hq] at hh; exact_mod_cast hh
  have hta: t≤(H:ℤ)^2 := by
    have hh : Complex.normSq z≤(H:ℝ)^2 := by rw [Complex.normSq_eq_norm_sq]; gcongr
    rw [hzn] at hh;exact_mod_cast hh
  refine ⟨p,q,t,hzn,hpos,hpa,hqa,hta,?_,?_⟩
  · rw [Complex.div_re,hzn,←add_div];simp [p,hx,hy,hu,hv]
  · rw [Complex.div_im,hzn,←sub_div];simp [q,hx,hy,hu,hv]

#print axioms cayley_num_den_height
#print axioms rationalize_gaussian_ratio
end RankClosure.Grid
