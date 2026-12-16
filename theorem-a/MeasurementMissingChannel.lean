import MeasurementChannelTransport
import MeasurementMissingVector
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# An actual physical channel from the missing hyperplane

The domain is not a formal existence hypothesis. Choose an orthonormal basis of the kernel
of the equal-Schmidt-vector functional on the system and environment and use the basis
coefficients as Kraus matrices. The orthonormality of the columns proves unitality of the
Heisenberg map, and the zero trace on each column excludes a full code.
-/
open scoped BigOperators Matrix
open Matrix QuantumPublicationMeasurement.MissingVector
namespace QuantumPublicationTargets.MissingChannel
open QuantumPublicationTargets.Transport

abbrev SE (d r : ℕ) := EuclideanSpace ℂ (Fin d × Fin r)

/-- The defining equal-Schmidt-vector functional. Its scale is immaterial. -/
def diagFun {r d : ℕ} (h : r ≤ d) : SE d r →ₗ[ℂ] ℂ where
  toFun z := ∑ i : Fin r, z (Fin.castLE h i,i)
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.mul_sum]

abbrev W {d r : ℕ} (h : r ≤ d) := LinearMap.ker (diagFun h)
noncomputable abbrev dimW {d r : ℕ} (h : r ≤ d) := Module.finrank ℂ (W h)

noncomputable def basisW {d r : ℕ} (h : r ≤ d) :=
  stdOrthonormalBasis ℂ (W h)

noncomputable def kraus {d r : ℕ} (h : r ≤ d) :
    Fin r → Matrix (Fin d) (Fin (dimW h)) ℂ :=
  fun e y i => ((basisW h i : W h) : SE d r) (y,e)

theorem column_in_hyperplane {d r : ℕ} (h : r ≤ d) (i : Fin (dimW h)) :
    ∑ j : Fin r, kraus h j (Fin.castLE h j) i = 0 :=
  (basisW h i).property

theorem kraus_unital {d r : ℕ} (h : r ≤ d) : unitalKraus (kraus h) := by
  classical
  rw [unitalKraus, pullback_matrix]
  ext i j
  simp only [Matrix.mul_one, sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  have hb := orthonormal_iff_ite.mp (basisW h).orthonormal i j
  change inner ℂ (((basisW h) i : W h) : SE d r) (((basisW h) j : W h) : SE d r) = _ at hb
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hb
  rw [Finset.sum_comm]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply] at hb
  refine Eq.trans ?_ hb
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro e _
  exact mul_comm _ _

/-- No code can have scalar Kraus coefficients along the full system: the diagonal trace of
each column vanishes, forcing separately every scalar of the alleged code to vanish. -/
theorem kraus_no_full_code {d r : ℕ} (h : r ≤ d) (hd : 0 < d) :
    ¬ fullCode (kraus h) := by
  classical
  rintro ⟨J,c,hJ,hK⟩
  have hc (e : Fin r) : c e = 0 := by
    let z := Fin.castLE h e
    have hs : (∑ v : Fin r, ∑ i, kraus h v (Fin.castLE h v) i * J i z) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_mul, column_in_hyperplane, zero_mul]
    simp_rw [hK] at hs
    simpa [z] using hs
  have hcapital (e : Fin r) : kraus h e * J = 0 := by
    ext x y
    simpa [Matrix.mul_apply, hc e] using hK e x y
  have hu := kraus_unital h
  change pullback (kraus h) 1 = 1 at hu
  have hleft := congrArg (fun X : Sq (Fin (dimW h)) => Jᴴ * X * J) hu
  rw [pullback_matrix, Matrix.mul_sum, Matrix.sum_mul] at hleft
  simp [Matrix.mul_assoc, hcapital] at hleft
  have hJm : Jᴴ * J = (1 : Sq (Fin d)) := by
    ext x y
    simpa [Matrix.mul_apply, Matrix.one_apply] using hJ x y
  rw [hJm] at hleft
  let i : Fin d := ⟨0,hd⟩
  have hbad := congrFun (congrFun hleft i) i
  simp at hbad


/-- Exact input dimension (not an input-dimension promise). -/
theorem dimension_law {d r : ℕ} (h : r ≤ d) (hr : 0 < r) :
    dimW h + 1 = d * r := by
  classical
  let j : Fin r := ⟨0,hr⟩
  have hn : diagFun h ≠ 0 := by
    intro hz
    let w : SE d r := WithLp.toLp 2 (fun p => if p.2 = j then (1 : ℂ) else 0)
    have hw := congrArg (fun F : SE d r →ₗ[ℂ] ℂ => F w) hz
    change (∑ t : Fin r, (if t = j then (1 : ℂ) else 0)) = 0 at hw
    simp at hw
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  simpa [dimW, W, SE] using hd

/-- Exact coordinate surjectivity of the Stinespring isometry *onto*
the missing hyperplane, for later construction of physical embeddings. -/
theorem lift_vectors {d r a k : ℕ} (h : r ≤ d) (hk : k*a < r)
    (X : Fin k → SystemAux d a) :
    ∃ (e : Fin r → ℂ) (C : Fin k → Fin a → Fin (dimW h) → ℂ),
      e ≠ 0 ∧ ∀ t b y v,
        (∑ i, kraus h v y i * C t b i) = X t (y,b) * e v := by
  classical
  obtain ⟨e,he,hs⟩ := common_environment_on_span h hk X
  have hX (t : Fin k) : X t ∈ allowed h e :=
    hs (Submodule.subset_span ⟨t,rfl⟩)
  let u (t : Fin k) (b : Fin a) : W h :=
    ⟨WithLp.toLp 2 (fun p => X t (p.1,b) * e p.2), hX t b⟩
  refine ⟨e,fun t b => (basisW h).repr (u t b),he,?_⟩
  intro t b y v
  have hz := (basisW h).sum_repr (u t b)
  let ev : W h →ₗ[ℂ] ℂ :=
    (LinearMap.proj (y,v)).comp ((WithLp.linearEquiv 2 ℂ _).toLinearMap.comp (W h).subtype)
  have hh := congrArg ev hz
  simp only [map_sum, map_smul] at hh
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- A physical lift for arbitrary k-column system-ancilla matrices, normalized
to a common unit environment coefficient vector (not merely a nonzero vector). -/
theorem lift_matrix {d r a k : ℕ} (h : r ≤ d) (hk : k*a < r)
    (X : Matrix (Fin d × Fin a) (Fin k) ℂ) :
    ∃ (c : Fin r → ℂ) (J : Matrix (Fin (dimW h) × Fin a) (Fin k) ℂ),
      (∑ v, star (c v) * c v) = 1 ∧
      ∀ v, ancillaKraus (A := Fin a) (kraus h) v * J = c v • X := by
  classical
  obtain ⟨e,C,he,hC⟩ := lift_vectors h hk (fun t p => X p t)
  let eu : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 e
  have hene : eu ≠ 0 := by
    intro hz
    exact he (congrArg WithLp.ofLp hz)
  let z : ℂ := (‖eu‖ : ℂ)⁻¹
  let cu := z • eu
  have hnorm : ‖cu‖ = 1 := norm_smul_inv_norm hene
  have hsc : ∑ v : Fin r, star (cu v) * cu v = 1 := by
    have hi := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ cu
    rw [hnorm] at hi
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
    calc
      (∑ v : Fin r, star (cu v) * cu v) = (∑ v : Fin r, cu v * star (cu v)) :=
        Finset.sum_congr rfl (fun v _ => mul_comm _ _)
      _ = 1 := by simpa [dotProduct] using hi
  refine ⟨fun v => cu v,fun p t => z * C t p.2 p.1,hsc,?_⟩
  intro v
  ext y t
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ancillaKraus, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.smul_apply, smul_eq_mul]
  change (∑ i, kraus h v y.1 i * (z * C t y.2 i)) = (z * e v) * X y t
  calc
    _ = z * ∑ i, kraus h v y.1 i * C t y.2 i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      exact mul_left_comm _ _ _
    _ = _ := by rw [hC t y.2 y.1 v]; ac_rfl

/-- General partial code recovery for a subspace embedding X. Both branches
use only literal finite Kraus matrices and a single code matrix J. -/
theorem partial_recovery {I O E T : Type*} [Fintype I] [Fintype O]
    [Fintype E] [Fintype T] (K : E → Matrix O I ℂ)
    (X : Matrix O T ℂ) (J : Matrix I T ℂ) (c : E → ℂ)
    (hc : (∑ v, star (c v) * c v)=1)
    (h : ∀ v, K v * J = c v • X) (A : Sq O) :
    Jᴴ * pullback K A * J = Xᴴ * A * X := by
  classical
  rw [pullback_matrix, Matrix.mul_sum, Matrix.sum_mul]
  calc
    _ = ∑ v, (K v * J)ᴴ * A * (K v * J) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (∑ v, star (c v) * c v) • (Xᴴ * A * X) := by
      simp [h, smul_smul, Finset.sum_smul, mul_comm]
    _ = _ := by rw [hc, one_smul]

/-- Every isometrically embedded k-dimensional system–ancilla subspace really has
its own isometric encoding J through the *same* amplifier of the same fixed
noncode channel. Recovery holds simultaneously for every observable A. -/
theorem subspace_recovery {d r a k : ℕ} (h : r ≤ d) (hk : k*a < r)
    (X : Matrix (Fin d × Fin a) (Fin k) ℂ) (hX : Xᴴ * X = 1) :
    ∃ J : Matrix (Fin (dimW h) × Fin a) (Fin k) ℂ,
      Jᴴ * J = 1 ∧ ∀ A : Sq (Fin d × Fin a),
      Jᴴ * pullback (ancillaKraus (A := Fin a) (kraus h)) A * J = Xᴴ * A * X := by
  obtain ⟨c,J,hc,hK⟩ := lift_matrix h hk X
  have hR := partial_recovery _ X J c hc hK
  refine ⟨J,?_,hR⟩
  have hh := hR 1
  have hu := unital_ancilla (T := Fin a) _ (kraus_unital h)
  change pullback _ 1 = 1 at hu
  simpa only [hu, Matrix.mul_one, hX] using hh
#print axioms dimension_law
#print axioms lift_vectors
#print axioms lift_matrix
#print axioms partial_recovery
#print axioms subspace_recovery
#print axioms kraus_unital
#print axioms kraus_no_full_code
end QuantumPublicationTargets.MissingChannel
