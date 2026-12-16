import MeasurementPairLowerReduction
/-! From a two-column dual certificate to a genuine qubit compression.
No SDP existence assumption enters the two geometric or soundness lemmas. -/
open scoped Matrix BigOperators
open Matrix
namespace QuantumPublicationTargets.TwoColumn
open PairReduction Transport
variable {U : Type*} [Fintype U]

/-- An additive matrix test of all deterministic binary outcomes. The
constant functional acts on the compressed identity (which need not be
identity for subnormalized/qubit witness columns). -/
structure SignTest (m k : ℕ) where
  c : Sq (Fin m) →+ ℝ
  l : Fin k → Sq (Fin m) →+ ℝ
  pos : ∀ (s : Fin k → Bool) (Q : Sq (Fin m)), positive Q →
    0 ≤ c Q + ∑ i, if s i then l i Q else -l i Q

def score {m k : ℕ} (T : SignTest m k) (W : Matrix U (Fin m) ℂ)
    (A : Fin k → Sq U) : ℝ :=
  T.c (Wᴴ * W) + ∑ i, T.l i (Wᴴ * A i * W)

theorem score_nonnegative [DecidableEq U] {m k : ℕ} (T : SignTest m k)
    (W : Matrix U (Fin m) ℂ) {A : Fin k → Sq U} (hA : compatible A) :
    0 ≤ score T W A := by
  classical
  obtain ⟨G,hG,h1,hm⟩ := hA
  let C := compressHom W
  have hM (i : Fin k) : (∑ s, if s i then T.l i (C (G s)) else -T.l i (C (G s))) =
      T.l i (C (A i)) := by
    rw [← hm i, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s i <;> simp [h]
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun s _ =>
    T.pos s (C (G s)) (positive_congruence (hG s) W))
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hp
  simp_rw [hM] at hp
  rw [← map_sum, ← map_sum,h1] at hp
  simpa [score,C,compressHom] using hp

/-- Orthogonal factorization of any U×m complex witness into its column span.
All columns share ONE isometry; its dimension is ≤m even if columns vanish. -/
theorem range_factor {m : ℕ} (W : Matrix U (Fin m) ℂ) :
    ∃ (q : ℕ) (X : Matrix U (Fin q) ℂ) (C : Matrix (Fin q) (Fin m) ℂ),
      q ≤ m ∧ Xᴴ * X = 1 ∧ X * C = W := by
  classical
  let v : Fin m → EuclideanSpace ℂ U := fun j => WithLp.toLp 2 (fun i => W i j)
  let S := Submodule.span ℂ (Set.range v)
  let V (j : Fin m) : S := ⟨v j,Submodule.subset_span ⟨j,rfl⟩⟩
  let B := stdOrthonormalBasis ℂ S
  let X : Matrix U (Fin (Module.finrank ℂ S)) ℂ :=
    fun i j => ((B j : S) : EuclideanSpace ℂ U) i
  refine ⟨_, X, fun j u => B.repr (V u) j, ?_, ?_, ?_⟩
  · apply (finrank_span_le_card (R := ℂ) (Set.range v)).trans
    rw [Set.toFinset_card]
    simpa using Fintype.card_range_le v
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    have hb := orthonormal_iff_ite.mp B.orthonormal i j
    change inner ℂ ((B i : S) : EuclideanSpace ℂ U) ((B j : S) : EuclideanSpace ℂ U) = _ at hb
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hb
    refine Eq.trans ?_ hb
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  · ext i j
    let ev : S →ₗ[ℂ] ℂ := (LinearMap.proj i).comp
      ((WithLp.linearEquiv 2 ℂ _).toLinearMap.comp S.subtype)
    have hz := congrArg ev (B.sum_repr (V j))
    simp only [map_sum, map_smul] at hz
    change (∑ n, X i n * B.repr (V j) n) = W i j
    refine Eq.trans ?_ hz
    apply Finset.sum_congr rfl
    intro n _
    exact mul_comm _ _

/-- Named existence gate. Every incompatible binary pair has a separating
dual test with only two witness columns (Wolf–Pérez-García–Fernández).
Importantly this statement contains no channels and assumes no incompatible
compression or compressed binary observables. -/
def TwoColumnSeparation (U : Type*) [Fintype U] [DecidableEq U] : Prop :=
  ∀ (A : Fin 2 → Sq U), (∀ i, binary (A i)) → ¬compatible A →
    ∃ (W : Matrix U (Fin 2) ℂ) (T : SignTest 2 2), score T W A < 0

theorem compression_of_separation [DecidableEq U] (sep : TwoColumnSeparation U) :
    PairCompression U := by
  intro A hb hbad
  obtain ⟨W,T,hneg⟩ := sep A hb hbad
  obtain ⟨k,X,C,hk,hX,rfl⟩ := range_factor W
  refine ⟨k,X,hk,hX,?_⟩
  intro hc
  have hn := score_nonnegative T C hc
  have hG : (X*C)ᴴ*(X*C)=Cᴴ*C := by
    calc
      _ = Cᴴ*(Xᴴ*X)*C := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hX, Matrix.mul_one]
  suffices hscore : score T (X*C) A = score T C (fun i => Xᴴ * A i * X) by
    exact (not_lt_of_ge hn) (hscore ▸ hneg)
  unfold score
  rw [hG]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem pairLower_of_two_column
    (sep : ∀ d a : ℕ, 1 ≤ a → 2*a < d → TwoColumnSeparation (Fin d × Fin a)) :
    pairLowerTarget :=
  pairLowerTarget_of_compression (fun d a ha hd => compression_of_separation (sep d a ha hd))

#print axioms score_nonnegative
#print axioms range_factor
#print axioms compression_of_separation
#print axioms pairLower_of_two_column
end QuantumPublicationTargets.TwoColumn
