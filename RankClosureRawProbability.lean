import RankClosureAlmostEvery
import RankClosureRandomTrial

/-! Theorem 6: exact fraction of bad draws before algebraic normalization. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix MvPolynomial
open scoped Matrix BigOperators

noncomputable def badRawGrid {ι:Type*} [Fintype ι] {b r:ι→ℕ} {d n:ℕ}
    (e:GridVar b r d ≃ Fin n) (M:ℕ) : Finset (Fin n→ℂ) := by
  classical
  exact (Fintype.piFinset (fun _:Fin n=>integerGrid M)).filter (fun g=>
    let W:=rawGramStack e (fun j=>(g j).re)
    ¬ (Function.Injective W.mulVec ∧ Function.Injective (stackSynth W).mulVec))

/-- Failure of either raw stack span or simultaneous product synthesis has probability
at most (d+2S)/(M+1) on {0,...,M}, for every admissible heterogeneous profile. -/
theorem raw_grid_failure_fraction {ι:Type*} [Fintype ι] (d:ℕ) (b r:ι→ℕ)
    (hd:0<d) (hb:∀ i,0<b i) (hn:d≤∑ i,b i*r i) (hs:∑ i,r i^2≤d^2)
    (hm:∀ i j,i≠j → b j=1 → r i≤b i*(d-r j)) {n:ℕ} (e:GridVar b r d ≃ Fin n) (M:ℕ) :
    ((badRawGrid e M).card:ℚ≥0)/((M:ℚ≥0)+1)^n ≤
      ((d+2*∑i,r i^2:ℕ):ℚ≥0)/((M:ℚ≥0)+1) := by
  classical
  obtain ⟨f₀,h₀,k₀⟩:=(ae_full_raw_ranks d b r hd hb hn hs hm e).exists
  obtain ⟨R,hR⟩:=exists_left_test (rawGramStack e f₀) h₀
  obtain ⟨L,hL⟩:=exists_left_test (stackSynth (rawGramStack e f₀)) k₀
  let W:=rawMvStack e
  let A:=mvStackSynth W
  let P:=((R.map C)*W).det
  let Q:=((L.map C)*A).det
  have hP(f:Fin n→ℝ) : eval (fun j=>(f j:ℂ)) P=(R*rawGramStack e f).det := by
    dsimp only [P,W];rw [eval_test_raw,rawMvStack_eval]
  have hQ(f:Fin n→ℝ) : eval (fun j=>(f j:ℂ)) Q=(L*stackSynth (rawGramStack e f)).det := by
    dsimp only [Q,A,W];rw [eval_test_raw,mvStackSynth_eval,rawMvStack_eval]
  have hne : P*Q≠0 := by
    intro he;have hx:=congrArg (eval (fun j=>(f₀ j:ℂ))) he
    simp only [map_mul,hP,hQ,hR,hL,Matrix.det_one,mul_one,map_zero] at hx;exact one_ne_zero hx
  have hW (x j) : (W x j).totalDegree≤1 := by
    apply (totalDegree_sub ..).trans
    exact max_le (by simp) ((totalDegree_mul ..).trans (by simp))
  have hA (x y) : (A x y).totalDegree≤2:= mvStackSynth_degree (b:=b) (r:=r) W 1 hW x y
  have hp : P.totalDegree≤d := by
    have hentry (x y) : (((R.map C)*W : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n) ℂ)) x y).totalDegree≤1 := by
      rw [Matrix.mul_apply];apply mvd_sum_le;intro z _
      exact (totalDegree_mul ..).trans (by simpa using hW z y)
    simpa [P] using mvd_det_le (R.map C*W) 1 hentry
  have hq : Q.totalDegree≤2*∑i,r i^2 := by
    have hentry (x y) : (((L.map C)*A : Matrix (CoeffCells (fun i=>Fin (r i))) (CoeffCells (fun i=>Fin (r i))) (MvPolynomial (Fin n) ℂ)) x y).totalDegree≤2 := by
      rw [Matrix.mul_apply];apply mvd_sum_le;intro z _
      exact (totalDegree_mul ..).trans (by simpa using hA z y)
    have hh:=mvd_det_le (L.map C*A) 2 hentry
    simpa [Q,CoeffCells,Fintype.card_sigma,pow_two,Nat.mul_comm] using hh
  have hdeg : (P*Q).totalDegree≤ d+2*∑i,r i^2 :=
    (totalDegree_mul ..).trans (Nat.add_le_add hp hq)
  let S:=integerGrid M
  have hc:(badRawGrid e M).card ≤ ((Fintype.piFinset (fun _:Fin n=>S)).filter
      (fun g=>eval g (P*Q)=0)).card := by
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hv,hbad⟩:=Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨hv,?_⟩
    by_contra h
    apply hbad
    let f:Fin n→ℝ:=fun j=>(g j).re
    have he:(fun j=>(f j:ℂ))=g := by
      funext j;exact integerGrid_real ((Fintype.mem_piFinset.mp hv) j)
    rw [←he,map_mul,hP,hQ] at h
    obtain ⟨hh,hk⟩:=mul_ne_zero_iff.mp h
    exact ⟨injective_of_det_left_test _ _ hh,injective_of_det_left_test _ _ hk⟩
  have hsz:=schwartz_zippel_totalDegree hne S
  have hsize : (S.card:ℚ≥0)=M+1 := by rw [show S.card=M+1 from integerGrid_card M];simp
  rw [hsize] at hsz
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
    (hsz.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdeg) (by positivity)))


/-- Failure is now defined operationally: no common change of input basis
normalizes the very same Kraus matrices to an extreme instrument of the requested ranks. -/
noncomputable def badRawInstrumentGrid {ι:Type*} [Fintype ι] {b r:ι→ℕ} {d n:ℕ}
    (e:GridVar b r d ≃ Fin n) (M:ℕ) : Finset (Fin n→ℂ) := by
  classical
  exact (Fintype.piFinset (fun _:Fin n=>integerGrid M)).filter (fun g=>
    ¬ RawNormalizable e (fun j=>(g j).re))

theorem raw_instrument_failure_lt_half {ι:Type*} [Fintype ι] (d:ℕ) (b r:ι→ℕ)
    (hd:0<d) (hb:∀ i,0<b i) (hn:d≤∑ i,b i*r i) (hs:∑ i,r i^2≤d^2)
    (hm:∀ i j,i≠j → b j=1 → r i≤b i*(d-r j)) {n:ℕ} (e:GridVar b r d ≃ Fin n) :
    let D:=d+2*∑i,r i^2
    let M:=2*D
    let F:=((badRawInstrumentGrid e M).card:ℚ≥0)/((M:ℚ≥0)+1)^n
    F≤(D:ℚ≥0)/((M:ℚ≥0)+1) ∧ F<1/2 := by
  classical
  let D:=d+2*∑i,r i^2
  let M:=2*D
  have hc : (badRawInstrumentGrid e M).card ≤ (badRawGrid e M).card := by
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hm',hbad⟩:=Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hm',fun h=>hbad (raw_normalizable_of_rank_tests e _ h)⟩
  have hh:= (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc : ((badRawInstrumentGrid e M).card:ℚ≥0)≤_) (by positivity : 0≤((M:ℚ≥0)+1)^n)).trans
    (raw_grid_failure_fraction d b r hd hb hn hs hm e M)
  refine ⟨hh,hh.trans_lt ?_⟩
  change (D:ℚ≥0)/(((2*D:ℕ):ℚ≥0)+1)<1/2
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast;ring_nf;simp

#print axioms raw_instrument_failure_lt_half

#print axioms raw_grid_failure_fraction

end RankClosure.Grid
