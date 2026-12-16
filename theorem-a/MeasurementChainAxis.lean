import MeasurementChainIndices
import MeasurementMatchingPositive
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.ChainAxis
open MatchingMatrices ChainIndices
variable {d : ℕ}
noncomputable def gamma (i : Fin d) : ℝ := 3/5 + ((i.val/2:ℕ):ℝ)/(100*(d+1:ℝ))
theorem gamma_bounds (i : Fin d) : 3/5 ≤ gamma i ∧ gamma i < 61/100 := by
  have hl : ((i.val/2:ℕ):ℝ) < (d:ℝ)+1 := by exact_mod_cast (show i.val/2<d+1 by omega)
  unfold gamma
  constructor
  · linarith [div_nonneg (Nat.cast_nonneg (i.val/2) : (0:ℝ) ≤ _) (by positivity : 0 ≤ 100*((d:ℝ)+1))]
  · rw [add_comm,← lt_sub_iff_add_lt]
    apply (div_lt_iff₀ (by positivity : 0 < 100*((d:ℝ)+1))).mpr
    linarith
noncomputable def off (i : Fin d) : ℝ := if lone i then 0 else Real.sqrt (1-(gamma i)^2)
noncomputable def diag (i : Fin d) : ℝ := if i.val%2=0 then gamma i else -gamma i
noncomputable def ydiag (i:Fin d) : ℝ := if lone i then 1 else diag i
noncomputable def zdiag (i:Fin d) : ℝ := if lone i then -1 else diag i
noncomputable def delta (i:Fin d) : ℝ := if lone i then 0 else 2*diag i
noncomputable def Y (d : ℕ) := band (pair (d:=d)) ydiag off
noncomputable def Z (d : ℕ) := band (pair (d:=d)) zdiag (fun i=> -off i)

theorem gp (i : Fin d) : gamma (pair i)= gamma i := by simp only [gamma,pair_index]
theorem op (i : Fin d) : off (pair i)=off i := by simp only [off,pair_lone,gp]
theorem dp (i : Fin d) (h:¬lone i) : diag (pair i)= -diag i := by
  have hh:=pair_parity i h
  have p1 := Nat.mod_lt i.val (by decide : 0<2)
  have p2 := Nat.mod_lt (pair i).val (by decide : 0<2)
  simp only [diag,gp]
  split_ifs <;> simp_all
theorem off_pos (i : Fin d) (hh:¬lone i) : 0<off i := by
  obtain ⟨a,b⟩:=gamma_bounds i
  simp only [off,hh,if_false]
  apply Real.sqrt_pos.2; nlinarith [mul_pos (show 0<1-gamma i by linarith) (show 0<1+gamma i by linarith)]
theorem unitY (i : Fin d) : ydiag i^2+off i^2=1 := by
  obtain ⟨a,b⟩:=gamma_bounds i
  by_cases hh:lone i
  · simp [ydiag,off,hh]
  · have h : 0≤1-gamma i^2 := by nlinarith [mul_pos (show 0<1-gamma i by linarith) (show 0<1+gamma i by linarith)]
    simp [ydiag,diag,off,hh,Real.sq_sqrt h]
theorem axes (d:ℕ) : (Y d).IsHermitian ∧ (Z d).IsHermitian ∧ Y d*Y d=1 ∧ Z d*Z d=1 := by
  refine ⟨herm pair pair_inv _ _ op,herm pair pair_inv _ _ (fun i=>by simp [op]),?_,?_⟩
  · apply reflection pair pair_inv _ _ unitY op
    intro i
    by_cases hh:lone i
    · simp [off,hh]
    · exact Or.inr (by simp [ydiag,pair_lone,hh,dp i hh])
  · refine reflection pair pair_inv _ _ ?_ (fun i => by simp [op]) ?_
    · intro i
      by_cases hh:lone i
      · simp [zdiag,off,hh]
      · simpa only [zdiag,ydiag,hh,if_false,neg_sq] using unitY i
    · intro i
      by_cases hh:lone i
      · simp [off,hh]
      · exact Or.inr (by simp [zdiag,pair_lone,hh,dp i hh])

theorem sum_diag (d:ℕ) : Y d+Z d=diagonal (fun i=>(delta i:ℂ)) := by
  rw [Y,Z,band_add,band_diag pair]
  congr 1
  · funext i; by_cases h:lone i <;> simp [ydiag,zdiag,delta,h]; ring
  · funext i; simp
theorem delta_inj : Function.Injective (delta (d:=d)) := by
  intro i j hj
  have ⟨ai,bi⟩:=gamma_bounds i
  have ⟨aj,bj⟩:=gamma_bounds j
  have hginj (e : gamma i=gamma j) : i.val/2=j.val/2 := by
    unfold gamma at e
    have eq : ((i.val/2:ℕ):ℝ)=((j.val/2:ℕ):ℝ) := by
      have hden : (100*((d:ℝ)+1))≠0 := by positivity
      exact (div_left_inj' hden).mp (add_left_cancel e)
    exact_mod_cast eq
  apply Fin.ext
  unfold delta diag at hj
  split_ifs at hj <;> first | contradiction | (exfalso;linarith) | (have hh:=hginj (by linarith); unfold lone at *; omega) | (unfold lone at *;omega)

#print axioms axes
#print axioms delta_inj
end QuantumPublicationTargets.ChainAxis
