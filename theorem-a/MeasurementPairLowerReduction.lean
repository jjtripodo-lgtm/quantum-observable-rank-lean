import MeasurementMissingChannel
/-!
# Reduction of the physical pair lower bound to one named qubit-compression theorem

The two comparison channels below have the *same input dimension*. Their environment
dimensions may differ, as permitted by pairLowerTarget. This is not an assumption of
reversible processing: the bad channel embeds every small subspace by its own isometry
which is the same for all observables on that subspace.
-/
open scoped Matrix BigOperators
open Matrix
namespace QuantumPublicationTargets.PairReduction
open Transport MissingChannel

/-- Basis relabelling defines a Stinespring isometry, with classical basis labels
sent into a tensor-product basis. -/
def copyKraus {O E I : Type*} [DecidableEq O] [DecidableEq E]
    (F : I ↪ O × E) : E → Matrix O I ℂ :=
  fun e x i => if F i = (x,e) then 1 else 0

theorem copy_unital {O E I : Type*} [Fintype O] [Fintype E]
    [DecidableEq O] [DecidableEq E] [DecidableEq I] (F : I ↪ O × E) :
    unitalKraus (copyKraus F) := by
  classical
  rw [unitalKraus, pullback_matrix]
  ext i j
  simp only [Matrix.mul_one, sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    copyKraus, Matrix.one_apply]
  rw [Finset.sum_comm]
  let f : O × E → ℂ := fun z =>
    star (if F i = z then (1:ℂ) else 0) * (if F j = z then 1 else 0)
  change (∑ y, ∑ x, f (y,x)) = _
  rw [← Fintype.sum_prod_type f]
  simp [f, mul_ite, F.injective.eq_iff, eq_comm]

theorem copy_full {O E I : Type*} [Fintype I] [DecidableEq O] [DecidableEq E]
    [DecidableEq I] (F : I ↪ O × E) (G : O ↪ I) (e₀ : E)
    (h : ∀ x, F (G x) = (x,e₀)) : fullCode (copyKraus F) := by
  classical
  let J : Matrix I O ℂ := fun i x => if i = G x then 1 else 0
  let c (e : E) : ℂ := if e = e₀ then 1 else 0
  refine ⟨J,c,?_,?_⟩
  · intro x y
    simp [J, apply_ite, G.injective.eq_iff, eq_comm]
  · intro e x y
    simp [J, c, mul_ite, h, copyKraus, Prod.ext_iff, eq_comm,
      ite_and]

/-- A reference channel on a specified, sufficiently large, finite domain. -/
theorem same_domain_full_reference (d D : ℕ) (hd : 0 < d) (hD : d ≤ D) :
    ∃ (f : ℕ) (L : Fin f → Matrix (Fin d) (Fin D) ℂ), 0 < f ∧
      unitalKraus L ∧ fullCode L := by
  classical
  let G : Fin d ↪ Fin D := ⟨Fin.castLE hD,Fin.castLE_injective hD⟩
  let F : Fin D ↪ Fin d × Fin (D+1) :=
    ⟨fun i => if hi : i.val < d then (⟨i.val,hi⟩,0) else (⟨0,hd⟩,i.succ), by
      intro i j hij
      by_cases hi : i.val < d <;> by_cases hj : j.val < d
      · simp only [hi, hj, dite_true, Prod.mk.injEq, and_true] at hij
        exact Fin.ext (congrArg (fun t : Fin d => t.val) hij)
      · simp [hi,hj] at hij
        exact (Fin.succ_ne_zero j hij.2.symm).elim
      · simp [hi,hj] at hij
      · simpa [hi,hj] using hij⟩
  exact ⟨D+1,copyKraus F,Nat.succ_pos _,copy_unital F,
    copy_full F G 0 (fun x => by simp [F,G,x.isLt])⟩

/-- Purely operator-theoretic (no channel inputs or Kraus matrices). One concrete
compression of a given incompatible tuple must still be incompatible. -/
def PairCompression (U : Type*) [Fintype U] [DecidableEq U] : Prop :=
  ∀ (B : Fin 2 → Sq U), (∀ i, binary (B i)) → ¬compatible B →
    ∃ (k : ℕ) (X : Matrix U (Fin k) ℂ), k ≤ 2 ∧ Xᴴ * X = 1 ∧
      ¬compatible (fun i => Xᴴ * B i * X)

theorem bad_preserves_pair {d a : ℕ} (h : 2*a < d)
    (pc : PairCompression (Fin d × Fin a)) (B : Fin 2 → Sq (Fin d × Fin a))
    (hb : ∀ i, binary (B i)) :
      compatible (fun i => pullback (ancillaKraus (A := Fin a) (kraus h)) (B i)) ↔ compatible B := by
  constructor
  · intro hp
    by_contra hin
    obtain ⟨k,X,hk,hX,hbad⟩ := pc B hb hin
    have hh : k*a < 2*a+1 := Nat.lt_succ_of_le (Nat.mul_le_mul_right a hk)
    obtain ⟨J,hJ,hR⟩ := subspace_recovery h hh X hX
    have hP := compatible_of_positive_unital (compressHom J)
      (fun P hp => positive_congruence hp J)
      (by change Jᴴ * (1 : Sq (Fin (dimW h) × Fin a)) * J = 1; simpa only [Matrix.mul_one] using hJ) hp
    change compatible (fun i => Jᴴ * pullback (ancillaKraus (A := Fin a) (kraus h)) (B i) * J) at hP
    exact hbad (by simpa only [hR] using hP)
  · exact compatible_pullback _ (unital_ancilla _ (kraus_unital h))

/-- Everything in the manuscript pair lower bound except the explicit
pre-existing two-observable compression theorem is discharged. -/
theorem pairLowerTarget_of_compression
    (pc : ∀ d a : ℕ, 1 ≤ a → 2*a < d → PairCompression (Fin d × Fin a)) :
    pairLowerTarget := by
  intro d a ha h
  let r := 2*a+1
  let D := dimW h
  have hdr : dimW h + 1 = d*(2*a+1) := dimension_law h (by omega)
  have hd : 0 < d := by omega
  have hDd : d ≤ D := by
    dsimp [D]
    have hh : d + d ≤ d*(2*a+1) := by
      have := Nat.mul_le_mul_left d (show 2 ≤ 2*a+1 by omega)
      simpa [Nat.mul_two] using this
    omega
  obtain ⟨f,L,hf,hu,hc⟩ := same_domain_full_reference d D hd hDd
  refine ⟨D,r,f,kraus h,L,by omega,by dsimp [r]; omega,hf,kraus_unital h,
    hu,kraus_no_full_code h hd,hc,?_⟩
  intro B hb
  exact (bad_preserves_pair h (pc d a ha h) B hb).trans
    (compatible_iff_of_fullCode _ (unital_ancilla _ hu) (fullCode_ancilla _ hc) B)

#print axioms same_domain_full_reference
#print axioms bad_preserves_pair
#print axioms pairLowerTarget_of_compression
end QuantumPublicationTargets.PairReduction
