module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section



/-!
# Rank closure: scalar finite-field incidence estimates

Private pinned-toolchain component. No full POVM classification is asserted.
The finite-dimensional counting, polarization and physical extremality bridges
are not asserted in this file. See the accompanying manuscript, Sections 2–3.
-/

namespace RankClosure

theorem affine_nonneg (a b t c : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ a + b * c)
    (ht : 0 ≤ t) (htb : t ≤ b) :
    0 ≤ a + t * c := by
  by_cases hc : 0 ≤ c
  · exact add_nonneg ha (mul_nonneg ht hc)
  · have hc' : c ≤ 0 := by linarith
    have h := mul_nonneg (sub_nonneg.mpr htb) (neg_nonneg.mpr hc')
    nlinarith only [hb, h]

theorem heavy_scalar_endpoint (d r p u : ℚ)
    (hr : d / 2 ≤ r) (hp : p ≤ 1 / 2)
    (hu : u ≤ (d - r) * (1 - p)) :
    2 * (r * p + u) ≤ d := by
  have hr' : 0 ≤ 2 * r - d := by linarith
  have hp' : 0 ≤ 1 - 2 * p := by linarith
  have h := mul_nonneg hr' hp'
  nlinarith only [h, hu]

theorem small_tag_weighted_endpoint {ι : Type*} (s : Finset ι)
    (d : ℚ) (b r p : ι → ℚ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hr : ∀ i ∈ s, 2 * r i ≤ d * b i)
    (hn : s.sum (fun i => b i * p i) = 1) :
    2 * s.sum (fun i => r i * p i) ≤ d := by
  calc
    2 * s.sum (fun i => r i * p i) =
        s.sum (fun i => 2 * (r i * p i)) := by rw [Finset.mul_sum]
    _ ≤ s.sum (fun i => d * (b i * p i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_right (hr i hi) (hp i hi)
      nlinarith only [h]
    _ = d := by rw [← Finset.mul_sum, hn, mul_one]

theorem endpoint_square_identity {ι : Type*} (s : Finset ι)
    (d : ℚ) (r p : ι → ℚ) :
    2 * d * (d - 2 * s.sum (fun i => r i * p i) +
      2 * d * (s.sum (fun i => p i ^ 2) - 1 / 4)) =
    d ^ 2 - s.sum (fun i => r i ^ 2) +
      s.sum (fun i => (r i - 2 * d * p i) ^ 2) := by
  have hs :
      s.sum (fun i => (r i - 2 * d * p i) ^ 2) =
      s.sum (fun i => r i ^ 2) -
        4 * d * s.sum (fun i => r i * p i) +
        4 * d ^ 2 * s.sum (fun i => p i ^ 2) := by
    calc
      _ = s.sum (fun i => r i ^ 2 - (4 * d) * (r i * p i) +
            (4 * d ^ 2) * p i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hs]
  ring

theorem full_endpoint_nonnegative {ι : Type*} (s : Finset ι)
    (d : ℚ) (r p : ι → ℚ)
    (hd : 0 < d) (hR : s.sum (fun i => r i ^ 2) ≤ d ^ 2) :
    0 ≤ d - 2 * s.sum (fun i => r i * p i) +
      2 * d * (s.sum (fun i => p i ^ 2) - 1 / 4) := by
  have hs : 0 ≤ s.sum (fun i => (r i - 2 * d * p i) ^ 2) := by
    apply Finset.sum_nonneg
    intro i hi
    exact sq_nonneg _
  have hm : 0 ≤ 2 * d * (d - 2 * s.sum (fun i => r i * p i) +
      2 * d * (s.sum (fun i => p i ^ 2) - 1 / 4)) := by
    rw [endpoint_square_identity]
    linarith
  by_contra! h
  have hd' : 0 < 2 * d := by linarith
  have hn := mul_neg_of_pos_of_neg hd' h
  linarith

theorem low_rank_cost (d L u v : ℚ)
    (hL : 0 ≤ L) (hL2 : L ≤ 2 * d)
    (hu : 2 * u ≤ d)
    (hend : 0 ≤ d - 2 * u + 2 * d * (v - 1 / 4)) :
    2 * L * u - L ^ 2 * v ≤ d * L - L ^ 2 / 4 := by
  have hzero : 0 ≤ d - 2 * u := by linarith
  have hf := affine_nonneg (d - 2 * u) (2 * d) L (v - 1 / 4)
    hzero hend hL hL2
  have hm := mul_nonneg hL hf
  nlinarith only [hm]

theorem low_cost_square (d L s : ℚ) :
    d * L - L ^ 2 / 4 ≤ d * L - L * s + s ^ 2 := by
  nlinarith only [sq_nonneg (s - L / 2)]

theorem high_cost_square (d L s : ℚ)
    (hL : 2 * d ≤ L) (hs : s ≤ d) :
    d ^ 2 ≤ d * L - L * s + s ^ 2 := by
  have ha : 0 ≤ d - s := by linarith
  have hb : 0 ≤ L - d - s := by linarith
  have h := mul_nonneg ha hb
  nlinarith only [h]

theorem rank_stratum_budget {ι : Type*} (s : Finset ι)
    (r l : ι → ℚ) :
    s.sum (fun i => 2 * r i * l i - l i ^ 2) ≤
      s.sum (fun i => r i ^ 2) := by
  apply Finset.sum_le_sum
  intro i hi
  nlinarith only [sq_nonneg (r i - l i)]

theorem low_rank_stratum {ι : Type*} (s : Finset ι)
    (d L z : ℚ) (r p : ι → ℚ)
    (hd : 0 < d) (hL : 0 ≤ L) (hL2 : L ≤ 2 * d)
    (hR : s.sum (fun i => r i ^ 2) ≤ d ^ 2)
    (hu : 2 * s.sum (fun i => r i * p i) ≤ d) :
    2 * L * s.sum (fun i => r i * p i) -
      L ^ 2 * s.sum (fun i => p i ^ 2) ≤ d * L - L * z + z ^ 2 := by
  exact le_trans (low_rank_cost d L
    (s.sum (fun i => r i * p i)) (s.sum (fun i => p i ^ 2))
    hL hL2 hu (full_endpoint_nonnegative s d r p hd hR))
    (low_cost_square d L z)

/-- The missing first endpoint of Lemma 4. Either every tag is light, or a single
heavy scalar tag bounds *all* other weights by its codimension. -/
theorem mixed_weighted_endpoint {ι : Type*} (s : Finset ι)
    (d : ℚ) (b r p : ι → ℚ) (hd : 0 ≤ d)
    (hb : ∀ i ∈ s, b i = 1 ∨ 2 ≤ b i)
    (hr : ∀ i ∈ s, r i ≤ d)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b j = 1 → r i ≤ b i * (d - r j))
    (hp : ∀ i ∈ s, 0 ≤ p i) (hhalf : ∀ i ∈ s, p i ≤ 1/2)
    (hn : s.sum (fun i => b i * p i) = 1) :
    2 * s.sum (fun i => r i * p i) ≤ d := by
  classical
  by_cases hsmall : ∀ i ∈ s, 2 * r i ≤ d * b i
  · exact small_tag_weighted_endpoint s d b r p hp hsmall hn
  push Not at hsmall
  obtain ⟨j, hj, hjbad⟩ := hsmall
  have hbj : b j = 1 := by
    rcases hb j hj with h | h
    · exact h
    · have ht := mul_le_mul_of_nonneg_left h hd
      linarith [hr j hj]
  have hjheavy : d / 2 ≤ r j := by rw [hbj, mul_one] at hjbad; linarith
  have hothers : (s.erase j).sum (fun i => r i * p i) ≤
      (d - r j) * (s.erase j).sum (fun i => b i * p i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hij, his⟩ := Finset.mem_erase.mp hi
    have h := mul_le_mul_of_nonneg_right (hpair i his j hj hij hbj) (hp i his)
    linarith only [h]
  have hsum := Finset.sum_erase_add s (fun i => b i * p i) hj
  rw [hn, hbj, one_mul] at hsum
  have heq : (s.erase j).sum (fun i => b i * p i) = 1-p j := by linarith
  rw [heq] at hothers
  have h := heavy_scalar_endpoint d (r j) (p j) _ hjheavy (hhalf j hj) hothers
  rw [← Finset.sum_erase_add s (fun i => r i * p i) hj]
  linarith only [h]

/-- Exact weighted two-endpoint inequality (Section 3, Lemma 4). The hypotheses
are scalar consequences of admissibility and of a putative polarized relation;
the theorem applies before any finite-field argument. -/
theorem weighted_rank_stratum {ι : Type*} (s : Finset ι)
    (d z : ℚ) (b r l : ι → ℚ)
    (hd : 0 < d) (hz : z ≤ d)
    (hb : ∀ i ∈ s, b i = 1 ∨ 2 ≤ b i)
    (hl : ∀ i ∈ s, 0 ≤ l i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b j = 1 → r i ≤ b i * (d - r j))
    (hR : s.sum (fun i => r i ^ 2) ≤ d ^ 2)
    (hL : 0 < s.sum (fun i => b i * l i))
    (hhalf : ∀ i ∈ s, 2 * l i ≤ s.sum (fun j => b j * l j)) :
    s.sum (fun i => 2 * r i * l i - l i ^ 2) ≤
      d * s.sum (fun i => b i * l i) - s.sum (fun i => b i * l i) * z + z^2 := by
  let L := s.sum (fun i => b i * l i)
  change 0 < L at hL
  change _ ≤ d*L-L*z+z^2
  by_cases hLo : L ≤ 2*d
  · let p := fun i => l i / L
    have hr : ∀ i ∈ s, r i ≤ d := by
      intro i hi
      have h1 : r i ^ 2 ≤ s.sum (fun j => r j ^ 2) :=
        Finset.single_le_sum (fun j _ => sq_nonneg (r j)) hi
      nlinarith only [h1, hR, hd, sq_nonneg (r i - d)]
    have hp : ∀ i ∈ s, 0 ≤ p i := fun i hi => div_nonneg (hl i hi) hL.le
    have hhp : ∀ i ∈ s, p i ≤ 1/2 := by
      intro i hi
      apply (div_le_iff₀ hL).mpr
      linarith [show 2*l i ≤ L from hhalf i hi]
    have hpL : ∀ i, L * p i = l i := by
      intro i
      change L * (l i / L) = l i
      rw [mul_comm, div_mul_cancel₀ _ hL.ne']
    have hn : s.sum (fun i => b i * p i) = 1 := by
      apply (mul_left_cancel₀ hL.ne')
      rw [mul_one, Finset.mul_sum]
      change _ = s.sum (fun i => b i*l i)
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm, hpL]
    have h := low_rank_stratum s d L z r p hd hL.le hLo hR
      (mixed_weighted_endpoint s d b r p hd.le hb hr hpair hp hhp hn)
    have heq : s.sum (fun i => 2*r i*l i-l i^2) =
        2*L*s.sum (fun i => r i*p i)-L^2*s.sum (fun i => p i^2) := by
      rw [Finset.mul_sum s (fun i => r i*p i) (2*L),
        Finset.mul_sum s (fun i => p i^2) (L^2), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hpL i]
      ring
    rwa [heq]
  · exact (rank_stratum_budget s r l).trans (hR.trans
      (high_cost_square d L z (le_of_not_ge hLo) hz))

/-- Natural-number interface of Lemma 4. Rearranged to avoid truncated
subtraction. There is no positive reserve assumption even on equality strata. -/
theorem weighted_rank_stratum_nat {ι : Type*} (s : Finset ι)
    (d z : ℕ) (b r l : ι → ℕ)
    (hd : 0 < d) (hz : z ≤ d)
    (hb : ∀ i ∈ s, 0 < b i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b j = 1 → r i + b i*r j ≤ b i*d)
    (hR : s.sum (fun i => r i^2) ≤ d^2)
    (hL : 0 < s.sum (fun i => b i*l i))
    (hhalf : ∀ i ∈ s, 2*l i ≤ s.sum (fun j => b j*l j)) :
    s.sum (fun i => 2*r i*l i) + s.sum (fun i => b i*l i)*z ≤
      d*s.sum (fun i => b i*l i) + z^2 + s.sum (fun i => l i^2) := by
  have h := weighted_rank_stratum s (d:ℚ) (z:ℚ) (fun i => b i) (fun i => r i)
    (fun i => l i) (by exact_mod_cast hd) (by exact_mod_cast hz)
    (by
      intro i hi
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hb i hi)) with h | h
      · exact Or.inl (by exact_mod_cast h.symm)
      · exact Or.inr (by exact_mod_cast (show 2 ≤ b i from h)))
    (by intro i _; exact_mod_cast Nat.zero_le (l i))
    (by
      intro i hi j hj hij h1
      have h1' : b j = 1 := by exact_mod_cast h1
      have hh : (r i:ℚ) + (b i:ℚ)*r j ≤ (b i:ℚ)*d := by
        exact_mod_cast (hpair i hi j hj hij h1')
      linarith only [hh])
    (by exact_mod_cast hR) (by exact_mod_cast hL)
    (by intro i hi; exact_mod_cast hhalf i hi)
  simp only [Finset.sum_sub_distrib] at h
  have h' : s.sum (fun i => 2*(r i:ℚ)*l i) + s.sum (fun i => (b i:ℚ)*l i)*z ≤
      d*s.sum (fun i => (b i:ℚ)*l i) + (z:ℚ)^2 + s.sum (fun i => (l i:ℚ)^2) := by
    linarith only [h]
  exact_mod_cast h'

#print axioms affine_nonneg
#print axioms heavy_scalar_endpoint
#print axioms small_tag_weighted_endpoint
#print axioms endpoint_square_identity
#print axioms full_endpoint_nonnegative
#print axioms low_rank_cost
#print axioms low_cost_square
#print axioms high_cost_square
#print axioms rank_stratum_budget
#print axioms low_rank_stratum
#print axioms mixed_weighted_endpoint
#print axioms weighted_rank_stratum
#print axioms weighted_rank_stratum_nat
end RankClosure
