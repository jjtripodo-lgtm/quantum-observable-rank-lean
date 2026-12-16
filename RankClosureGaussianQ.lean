import RankClosureCramer

/-! Literal rational real and imaginary parts of a normalized Cayley frame
whose Hermitian coordinates and coordinate isometry are rational. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix Polynomial
open scoped BigOperators Matrix

def gaussianQ : Subfield ℂ where
  carrier := {z | ∃ p q : ℚ, z.re=(p:ℝ) ∧ z.im=(q:ℝ)}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by
    rintro x y ⟨p,q,hp,hq⟩ ⟨s,t,hs,ht⟩
    exact ⟨p+s,q+t,by simp [hp,hq,hs,ht]⟩
  neg_mem' := by
    rintro x ⟨p,q,hp,hq⟩
    exact ⟨-p,-q,by simp [hp,hq]⟩
  mul_mem' := by
    rintro x y ⟨p,q,hp,hq⟩ ⟨s,t,hs,ht⟩
    exact ⟨p*s-q*t,p*t+q*s,by simp [Complex.mul_re,Complex.mul_im,hp,hq,hs,ht]⟩
  inv_mem' := by
    rintro x ⟨p,q,hp,hq⟩
    exact ⟨p/(p*p+q*q),-q/(p*p+q*q),by
      simp [Complex.inv_re,Complex.inv_im, Complex.normSq_apply,hp,hq,div_eq_mul_inv]⟩

theorem I_mem_gaussianQ : Complex.I∈gaussianQ := ⟨0,1,by simp⟩

theorem det_mem_subfield {m : Type*} [Fintype m] [DecidableEq m] (F : Subfield ℂ)
    (A : Matrix m m ℂ) (hA : ∀ i j,A i j ∈ F) : A.det∈F := by
  let B : Matrix m m F := fun i j=>⟨_,hA i j⟩
  have hh := F.subtype.map_det B
  have hi : (B.map F.subtype)=A := rfl
  rw [RingHom.mapMatrix_apply,hi] at hh
  exact hh ▸ B.det.property

theorem cayleyStack_mem_subfield {m n : Type*} [Fintype m] [DecidableEq m] (F : Subfield ℂ)
    (D : Matrix m m ℂ) (J : Matrix m n ℂ) (hD : Dᴴ= -D) (hd : ∀ i j,D i j∈F) (hJ : ∀ i j,J i j∈F) :
    ∀ i j, cayleyStack D J i j∈F := by
  have hone (x y : m) : (1 : Matrix m m ℂ) x y∈F := by
    by_cases h : x=y <;> simp [Matrix.one_apply,h]
  have hleft (x y : m) : (1-D) x y ∈ F := F.sub_mem (hone _ _) (hd _ _)
  have hright (x y : m) : (1+D) x y ∈ F := F.add_mem (hone _ _) (hd _ _)
  have hmul (x : m) (y : n) : (((1+D)*J : Matrix m n ℂ) x y)∈ F := by
    rw [Matrix.mul_apply]; exact F.sum_mem (fun k _=>F.mul_mem (hright _ _) (hJ _ _))
  have hden := det_mem_subfield F (1-D) hleft
  have hnz := (skew_denom_unit D hD).ne_zero
  intro i j
  have hnum : cayleyNum D J i j∈F := by
    apply det_mem_subfield F
    intro x y
    rw [Matrix.updateCol_apply]; split
    · exact hmul _ _
    · exact hleft _ _
  have hid := congrFun (congrFun (cayleyNum_eq D hD J) i) j
  change _=(1-D).det*cayleyStack D J i j at hid
  have eq : cayleyStack D J i j = (cayleyNum D J i j)/(1-D).det := by
    rw [hid]; field_simp
  rw [eq]; exact F.div_mem hnum hden

theorem skewReal_gaussianQ {m : Type*} [LinearOrder m] (f : m×m→ℝ)
    (hf : ∀ z,∃ k : ℕ,f z=(k:ℝ)) : ∀ i j,skewReal f i j∈gaussianQ := by
  have ht (z:m×m) : (f z:ℂ)∈gaussianQ := by
    obtain ⟨k,hk⟩ := hf z; rw [hk]; simp
  intro i j
  apply gaussianQ.mul_mem I_mem_gaussianQ
  change hermEntries _ _ i j∈gaussianQ
  unfold hermEntries
  split
  · exact ht _
  · split
    · exact gaussianQ.add_mem (ht _) (gaussianQ.mul_mem (ht _) I_mem_gaussianQ)
    · exact gaussianQ.sub_mem (ht _) (gaussianQ.mul_mem (ht _) I_mem_gaussianQ)

#print axioms cayleyStack_mem_subfield
#print axioms skewReal_gaussianQ
end RankClosure.Grid
