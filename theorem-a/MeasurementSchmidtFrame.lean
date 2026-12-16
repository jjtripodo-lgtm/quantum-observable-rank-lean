import MeasurementCodeExtraction
/-! An explicit two-column full-Schmidt frame for every d ≤ 2a.
The columns have disjoint system supports, with independently normalized
amplitudes. Exact certification needs full Schmidt support, not balanced
singular values. This alternative construction does not assert the
balanced-bank quantitative constant. -/
open scoped Matrix BigOperators
open Matrix
namespace QuantumPublicationTargets.SchmidtFrame
open CodeExtraction
section
variable {O A : Type*} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]

/-- Each column i receives its own nonempty group; system labels in a group
occupy different trusted-ancilla slots. -/
theorem frame_of_slots (g : O→Fin 2) (b : O→A)
    (hi : Function.Injective (fun x => (g x,b x))) (hs : Function.Surjective g) :
    ∃ X : Matrix (O×A) (Fin 2) ℂ, Xᴴ*X=1 ∧ fullSchmidt X := by
  classical
  let F (i : Fin 2) : Finset O := Finset.univ.filter (fun x => g x=i)
  have hp (i : Fin 2) : 0 < (F i).card := by
    obtain ⟨x,hx⟩ := hs i
    exact Finset.card_pos.mpr ⟨x,by simp [F,hx]⟩
  let m (i : Fin 2) : ℝ := (Real.sqrt ((F i).card : ℝ))⁻¹
  have hm (i : Fin 2) : 0 < m i := by
    apply inv_pos.mpr (Real.sqrt_pos.mpr ?_)
    exact_mod_cast hp i
  have hnorm (i : Fin 2) : ((F i).card : ℂ) * ((m i : ℝ) : ℂ)^2=1 := by
    suffices hh : ((F i).card : ℝ)*(m i)^2=1 by
      simpa using congrArg Complex.ofReal hh
    have hi := Real.sq_sqrt (show 0 ≤ ((F i).card : ℝ) by positivity)
    have hsq : 0 < Real.sqrt ((F i).card : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp i)
    dsimp [m]
    field_simp
    linarith
  let X : Matrix (O×A) (Fin 2) ℂ := fun p i =>
    if b p.1=p.2 ∧ g p.1=i then (m i : ℂ) else 0
  refine ⟨X,?_,?_⟩
  · ext i j
    have inner (o:O) : (∑ a, star (X (o,a) i)*X (o,a) j) =
        if g o=i ∧ g o=j then (m i : ℂ)*(m j : ℂ) else 0 := by
      rw [Finset.sum_eq_single (b o)]
      · by_cases e : g o=i <;> by_cases f : g o=j <;> simp_all [X]
      · intro p _ h
        simp [X,Ne.symm h]
      · simp
    simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,inner,Matrix.one_apply]
    by_cases eq : i=j
    · subst j
      simp only [and_self,if_true]
      rw [← Finset.sum_filter]
      simpa [F,pow_two] using hnorm i
    · rw [if_neg eq]
      exact Finset.sum_eq_zero (fun o _ => if_neg (fun h => eq (h.1.symm.trans h.2)))
  · let D : Matrix (A×Fin 2) O ℂ := fun p o =>
      if (b o,g o)=p then ((m p.2 : ℂ))⁻¹ else 0
    refine ⟨D,?_⟩
    ext o q
    rw [Matrix.mul_apply,Finset.sum_eq_single (b q,g q)]
    · have hj : b o=b q ∧ g o=g q ↔ o=q := by
        refine ⟨fun h => hi (Prod.ext h.2 h.1),fun h => ?_⟩
        subst q
        exact ⟨rfl,rfl⟩
      by_cases h : o=q
      · subst q
        simp [slices,X,D,(show ((m (g o):ℝ):ℂ) ≠ 0 by exact_mod_cast (hm (g o)).ne')]
      · simp [slices,X,D,h,hj]
    · intro p _ hn
      simp [D,Ne.symm hn]
    · simp

/-- The cutoff d≤2a exactly supplies an available pair of ancilla slots
for every consecutive pair of system labels, including the odd endpoint. -/
theorem explicit_frame (d a : ℕ) (hd : 2≤d) (ha : d≤2*a) :
    ∃ X : Matrix (Fin d×Fin a) (Fin 2) ℂ, Xᴴ*X=1 ∧ fullSchmidt X := by
  let g (o : Fin d) : Fin 2 := ⟨o.val%2,Nat.mod_lt _ (by decide)⟩
  let b (o : Fin d) : Fin a := ⟨o.val/2,by omega⟩
  apply frame_of_slots g b
  · intro i j he
    have h1 := congrArg (fun x : Fin 2 × Fin a => x.1.val) he
    have h2 := congrArg (fun x : Fin 2 × Fin a => x.2.val) he
    dsimp [g,b] at h1 h2
    apply Fin.ext
    omega
  · intro i
    refine ⟨⟨i.val,by omega⟩,Fin.ext ?_⟩
    exact Nat.mod_eq_of_lt i.isLt
end
#print axioms frame_of_slots
#print axioms explicit_frame
end QuantumPublicationTargets.SchmidtFrame
