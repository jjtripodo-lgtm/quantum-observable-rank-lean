import MeasurementTraceDual
/-! Minimize a Hermitian linear price over contractions with an actual same-space symmetry. -/
open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix Unitary
namespace QuantumPublicationTargets.SpectralSign
open TraceDual
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A Hermitian linear trace price on the contraction interval attains its
minimum at a symmetry. No general spectral-norm/convex-extreme theorem is used. -/
theorem symmetry_minimizes (C : Sq U) (hC : C.IsHermitian) :
    ∃ S : Sq U, S.IsHermitian ∧ S*S=1 ∧
      ∀ B : Sq U, (1+B).PosSemidef → (1-B).PosSemidef → pairing S C ≤ pairing B C := by
  classical
  let V : Sq U := hC.eigenvectorUnitary
  have hV : Vᴴ*V = 1 := Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hV' : V*Vᴴ = 1 := Unitary.coe_mul_star_self hC.eigenvectorUnitary
  let e := hC.eigenvalues
  let D : Sq U := diagonal fun i => (e i : ℂ)
  have hc : C = V*D*Vᴴ := hC.spectral_theorem
  let s (i : U) : ℝ := if 0 ≤ e i then -1 else 1
  let J : Sq U := diagonal fun i => (s i : ℂ)
  have hJ : J.IsHermitian := by
    apply isHermitian_diagonal_of_self_adjoint
    ext i
    simp
  have hJ2 : J*J=1 := by
    dsimp only [J]; rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j; simp [s]; split <;> simp
    · simp [h]
  let S := V*J*Vᴴ
  have hS : S.IsHermitian := by
    change (V*J*Vᴴ)ᴴ = V*J*Vᴴ
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hJ.eq,Matrix.mul_assoc]
  have hS2 : S*S=1 := by
    calc
      _ = V*J*(Vᴴ*V)*J*Vᴴ := by simp only [S,Matrix.mul_assoc]
      _ = 1 := by rw [hV,Matrix.mul_one,Matrix.mul_assoc V J J,hJ2,Matrix.mul_one,hV']
  have form (B : Sq U) : pairing B C = ∑ i, ((Vᴴ*B*V) i i).re * e i := by
    unfold pairing
    rw [hc]
    have ht : (B*(V*D*Vᴴ)).trace = ((Vᴴ*B*V)*D).trace := by
      rw [← Matrix.mul_assoc B (V*D) Vᴴ,trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [ht]
    simp [D,Matrix.trace,Matrix.diag,Matrix.mul_diagonal]
  refine ⟨S,hS,hS2,fun B Hp Hm => ?_⟩
  rw [form,form]
  have hs : Vᴴ*S*V=J := by
    calc
      _ = (Vᴴ*V)*J*(Vᴴ*V) := by simp only [S,Matrix.mul_assoc]
      _ = _ := by rw [hV,Matrix.one_mul,Matrix.mul_one]
  rw [hs]
  apply Finset.sum_le_sum
  intro i _
  have p := (Complex.nonneg_iff.mp ((Hp.conjTranspose_mul_mul_same V).diag_nonneg (i:=i))).1
  have m := (Complex.nonneg_iff.mp ((Hm.conjTranspose_mul_mul_same V).diag_nonneg (i:=i))).1
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hV,Matrix.add_apply,one_apply_eq,
    Complex.add_re,Complex.one_re] at p
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hV,Matrix.sub_apply,one_apply_eq,
    Complex.sub_re,Complex.one_re] at m
  simp only [J,diagonal_apply_eq,Complex.ofReal_re,s]
  split
  · exact mul_le_mul_of_nonneg_right (by linarith) ‹0 ≤ e i›
  · exact mul_le_mul_of_nonpos_right (by linarith) (le_of_lt (lt_of_not_ge ‹¬0 ≤ e i›))
#print axioms symmetry_minimizes
end QuantumPublicationTargets.SpectralSign
