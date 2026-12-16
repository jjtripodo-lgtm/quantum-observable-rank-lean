import RankClosureRandomTest
import RankClosureRationalInstrument
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Nullity of a nontrivial complex polynomial on real coordinates, by Fubini
and the finite number of roots of a nonzero polynomial on each generic line. -/
set_option warningAsError true
namespace RankClosure.Grid
open Filter Set MeasureTheory MvPolynomial Matrix
open scoped Matrix BigOperators ComplexOrder

private theorem eval_real_cont {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x : Fin n→ℝ => MvPolynomial.eval (fun j=>(x j:ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous (fun _ : Fin n→ℝ => a))
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | mul_X p j hp => simpa [Pi.mul_def,Function.comp_def] using hp.mul (Complex.continuous_ofReal.comp (continuous_apply j))

theorem ae_nonzero_real_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (x₀ : Fin n→ℝ) (h₀ : eval (fun j=>(x₀ j:ℂ)) P≠0) :
    ∀ᵐ x : Fin n→ℝ,eval (fun j=>(x j:ℂ)) P≠0 := by
  classical
  induction n with
  | zero =>
    apply Filter.Eventually.of_forall
    intro x
    rwa [Subsingleton.elim x x₀]
  | succ n ih =>
    let T:=finSuccEquiv ℂ n P
    let tail (w : Fin (n+1)→ℝ) (i:Fin n):=w i.succ
    let cfun (x:Fin n→ℝ) := fun j=>(x j:ℂ)
    let spec (x:Fin n→ℝ) := T.map (eval (cfun x))
    have line (y:ℝ) (x:Fin n→ℝ) :
        eval (fun j=>(((Fin.cons (α:=fun _=>ℝ) y x) j:ℝ):ℂ)) P=(spec x).eval (y:ℂ) := by
      convert! eval_eq_eval_mv_eval' (cfun x) (y:ℂ) P using 2
      congr 1;funext j;refine Fin.cases ?_ (fun i=>?_) j <;>simp [cfun]
    have hspec : spec (tail x₀)≠0 := by
      intro hz
      apply h₀
      have hx : Fin.cons (α:=fun _=>ℝ) (x₀ 0) (tail x₀)=x₀ := Fin.cons_self_tail x₀
      have he:=line (x₀ 0) (tail x₀)
      rw [hx,hz,Polynomial.eval_zero] at he
      exact he
    let j:=(spec (tail x₀)).natDegree
    have hc : eval (cfun (tail x₀)) (T.coeff j)≠0 := by
      rw [←Polynomial.coeff_map];exact Polynomial.leadingCoeff_ne_zero.mpr hspec
    have iht:=ih (T.coeff j) (tail x₀) hc
    let pred (y:ℝ) (x:Fin n→ℝ):=eval (fun j=>(((Fin.cons (α:=fun _=>ℝ) y x) j:ℝ):ℂ)) P≠0
    have hp : MeasurableSet {z:ℝ×(Fin n→ℝ) | pred z.1 z.2} := by
      have hcont : Continuous (fun z:ℝ×(Fin n→ℝ)=> (Fin.cons (α:=fun _=>ℝ) z.1 z.2 : Fin (n+1)→ℝ)) := by
        apply continuous_pi;intro i;refine Fin.cases ?_ (fun j=>?_) i
        · simpa using (continuous_fst : Continuous (Prod.fst : ℝ×(Fin n→ℝ)→ℝ))
        · simpa [Function.comp_def] using (continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : ℝ×(Fin n→ℝ)→_))
      exact (isOpen_ne_fun ((eval_real_cont P).comp hcont) continuous_const).measurableSet
    have hprod : ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure (Fin n→ℝ)), pred z.1 z.2 := by
      apply (Measure.ae_prod_iff_ae_ae hp).mpr
      apply (Measure.ae_ae_comm hp).mpr
      filter_upwards [iht] with x hx
      have hq : spec x≠0 := fun h=>hx (by
        change eval (cfun x) (T.coeff j)=0
        rw [←Polynomial.coeff_map];change (spec x).coeff j=0;rw [h,Polynomial.coeff_zero])
      have hfin : Set.Finite {y:ℝ | (spec x).eval (y:ℂ)=0} :=
        (Polynomial.finite_setOf_isRoot hq).preimage Complex.ofReal_injective.injOn
      rw [ae_iff];simpa [pred,line] using hfin.measure_zero volume
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0).quasiMeasurePreserving.ae hprod
    filter_upwards [he] with x hx
    change pred (x 0) (fun j=>x (Fin.succAbove 0 j)) at hx
    have hre : Fin.cons (α:=fun _=>ℝ) (x 0) (fun j=>x (Fin.succAbove 0 j))=x:=by
      funext j;refine Fin.cases ?_ (fun i=>?_) j <;>simp
    simpa only [pred,hre] using hx



/-- Raw Kraus entries are the real and imaginary coordinates without any
normalization, with every tag, row, and Kraus label independent. -/
def ordinaryRaw {ι : Type*} {b r : ι→ℕ} {d n : ℕ}
    (e : GridVar b r d ≃ Fin n) (f : Fin n→ℝ) (i:ι) (a:Fin (r i)) :
    Matrix (Fin (b i)) (Fin d) ℂ := fun t j=>phys (f ∘ e) ⟨i,t⟩ a j

/-- Conjugated raw coefficient stack in the Choi Gram convention. -/
def rawGramStack {ι : Type*} {b r : ι→ℕ} {d n:ℕ}
    (e : GridVar b r d ≃ Fin n) (f : Fin n→ℝ) :
    Matrix (CayleyRow b r) (Fin d) ℂ :=
  fun z j=> star (ordinaryRaw e f z.1.1 z.2 z.1.2 j)

noncomputable def rawMvStack {ι : Type*} {b r : ι→ℕ} {d n:ℕ}
    (e : GridVar b r d ≃ Fin n) : Matrix (CayleyRow b r) (Fin d) (MvPolynomial (Fin n) ℂ) :=
  fun z j=>X (e (varAt z.1 z.2 j false))-X (e (varAt z.1 z.2 j true))*C Complex.I

theorem rawMvStack_eval {ι : Type*} {b r : ι→ℕ} {d n:ℕ}
    (e : GridVar b r d ≃ Fin n) (f : Fin n→ℝ) :
    (rawMvStack e).map (eval (fun j=>(f j:ℂ)))=rawGramStack e f := by
  ext z j
  simp [rawMvStack,rawGramStack,ordinaryRaw,phys,Matrix.map_apply,sub_eq_add_neg]

theorem eval_test_raw {n:ℕ} {a c:Type*} [Fintype a] [DecidableEq a] [Fintype c]
    (R:Matrix a c ℂ) (W:Matrix c a (MvPolynomial (Fin n) ℂ)) (f:Fin n→ℝ) :
    eval (fun j=>(f j:ℂ)) ((R.map C)*W).det=(R*W.map (eval (fun j=>(f j:ℂ)))).det := by
  let φ:=eval (fun j=>(f j:ℂ))
  change φ (((R.map C)*W).det)=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul]
  congr 2;ext x y;exact eval_C _

theorem ae_full_raw_ranks {ι : Type*} [Fintype ι] (d : ℕ) (b r : ι→ℕ)
    (hd:0<d) (hb:∀ i,0<b i) (hn:d≤∑ i,b i*r i) (hs:∑ i,r i^2≤d^2)
    (hm:∀ i j,i≠j → b j=1 → r i≤b i*(d-r j)) {n:ℕ} (e:GridVar b r d ≃ Fin n) :
    ∀ᵐ f:Fin n→ℝ,Function.Injective (rawGramStack e f).mulVec ∧
      Function.Injective (stackSynth (rawGramStack e f)).mulVec := by
  classical
  obtain ⟨K,_,hK,hS⟩:=bounded_gaussian_integer_raw_instrument d b r hd hb hn hs hm
  let v : GridVar b r d→ℝ := fun ⟨i,t,a,j,h⟩=>if h then -(K ⟨i,t⟩ a j).im else (K ⟨i,t⟩ a j).re
  let f₀:=v ∘ e.symm
  have hraw : rawGramStack e f₀=stackRows K := by
    have hv : f₀ ∘ e = v := by funext w;simp [f₀]
    ext z j
    change star (phys (f₀ ∘ e) z.1 z.2 j)=K z.1 z.2 j
    rw [hv]
    apply Complex.ext <;> simp [phys,v,varAt]
  obtain ⟨L,hL⟩:=exists_left_test (stackSynth (stackRows K))
    ((flagSynthMat_injective_iff (r:=fun i=>Fin (r i)) b _ _).mpr hS)
  obtain ⟨R,hR⟩:=exists_left_test (stackRows K) hK
  let W:=rawMvStack e
  let P:=((R.map C)*W).det
  let Q:=((L.map C)*mvStackSynth W).det
  have hP(f:Fin n→ℝ) : eval (fun j=>(f j:ℂ)) P=(R*rawGramStack e f).det := by
    dsimp only [P,W];rw [eval_test_raw,rawMvStack_eval]
  have hQ(f:Fin n→ℝ) : eval (fun j=>(f j:ℂ)) Q=(L*stackSynth (rawGramStack e f)).det := by
    dsimp only [Q,W];rw [eval_test_raw,mvStackSynth_eval,rawMvStack_eval]
  have p₀ : eval (fun j=>(f₀ j:ℂ)) P≠0:=by rw [hP,hraw,hR,Matrix.det_one];exact one_ne_zero
  have q₀ : eval (fun j=>(f₀ j:ℂ)) Q≠0:=by rw [hQ,hraw,hL,Matrix.det_one];exact one_ne_zero
  filter_upwards [ae_nonzero_real_eval P f₀ p₀,ae_nonzero_real_eval Q f₀ q₀] with f hp hq
  rw [hP] at hp;rw [hQ] at hq
  exact ⟨injective_of_det_left_test _ _ hp,injective_of_det_left_test _ _ hq⟩


/-- The original array, after a single invertible (common) right matrix, must implement
a jointly extreme physical instrument with the exact least Kraus sizes. -/
def RawNormalizable {ι:Type*} [Fintype ι] {d n:ℕ} {b r:ι→ℕ}
    (e:GridVar b r d ≃ Fin n) (f:Fin n→ℝ) : Prop :=
  ∃ C:(Matrix (Fin d) (Fin d) ℂ)ˣ,
    let K:=fun i (a:Fin (r i))=>ordinaryRaw e f i a*(C:Matrix (Fin d) (Fin d) ℂ)
    (fun i=>krausMap (K i))∈(instrumentSet d b).extremePoints ℝ ∧
      ∀ i,IsLeast {m:ℕ|∃ T:Fin m→Matrix (Fin (b i)) (Fin d) ℂ,krausMap (K i)=krausMap T} (r i)

theorem raw_normalizable_of_rank_tests {ι:Type*} [Fintype ι] {d n:ℕ} {b r:ι→ℕ}
    (e:GridVar b r d ≃ Fin n) (f:Fin n→ℝ)
    (h:Function.Injective (rawGramStack e f).mulVec ∧ Function.Injective (stackSynth (rawGramStack e f)).mulVec) :
    RawNormalizable e f := by
  classical
  let F:=unstack (rawGramStack e f)
  have hspan:Function.Injective (stackRows F).mulVec:=h.1
  have hi :Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ=>∑ t,(F t)ᴴ*H t.1*F t):=
    (flagSynthMat_injective_iff (r:=fun i=>Fin (r i)) b _ _).mp h.2
  have hG := Matrix.PosDef.conjTranspose_mul_self (stackRows F) hspan
  rw [stack_gram] at hG
  obtain ⟨C,hC⟩ := exists_whitener _ hG
  let W (t : FlagSlots b) := F t*(C:Matrix (Fin d) (Fin d) ℂ)
  have hnW : ∑ t,(W t)ᴴ*W t=1 := by
    simpa only [W,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc] using hC
  have hI : Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ=>∑ t,(W t)ᴴ*H t.1*W t) := by
    intro X Y h
    apply hi
    have hh : (C:Matrix (Fin d) (Fin d) ℂ)ᴴ*(∑ t,(F t)ᴴ*X t.1*F t)*(C:Matrix (Fin d) (Fin d) ℂ)=
        (C:Matrix (Fin d) (Fin d) ℂ)ᴴ*(∑ t,(F t)ᴴ*Y t.1*F t)*(C:Matrix (Fin d) (Fin d) ℂ) := by
      simpa only [W,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc] using h
    have h' := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ =>
      ((C⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)ᴴ * M * ((C⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)) hh
    have hl : ((C⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)ᴴ *
        (C:Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by rw [← conjTranspose_mul]; simp
    simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul, Units.mul_inv_cancel_right] using h'
  let K (i:ι) (a:Fin (r i)) : Matrix (Fin (b i)) (Fin d) ℂ := fun t j=>star (W ⟨i,t⟩ a j)
  let Φ (i:ι) := krausMap (K i)
  let E (i:ι) : Matrix (Fin (b i)×Fin d) (Fin (b i)×Fin d) ℂ := (tagFrame (r:=fun i=>Fin (r i)) b W i)ᴴ*tagFrame (r:=fun i=>Fin (r i)) b W i
  have hEC : ∀ i,choiOf (Φ i)=E i := by
    intro i
    rw [show Φ i=krausMap (K i) from rfl,choiOf_krausMap]
    ext p q
    simp [E,K,tagFrame,Matrix.mul_apply,Matrix.conjTranspose_apply]
  obtain ⟨hE,hR⟩ := extreme_choi_of_normalized_frame (r:=fun i=>Fin (r i)) b W hnW hI
  have hE' : instrumentEquiv d b Φ=E := funext hEC
  have hΦ : Φ∈(instrumentSet d b).extremePoints ℝ := by
    apply (instrumentEquiv d b).injective.mem_set_image.mp
    rw [image_extreme_instruments,hE']
    exact hE

  let U:(Matrix (Fin d) (Fin d) ℂ)ˣ := Units.map (starRingEnd ℂ).mapMatrix.toMonoidHom C
  have hUK (i:ι) (a:Fin (r i)) : ordinaryRaw e f i a*(U:Matrix (Fin d) (Fin d) ℂ)=K i a := by
    ext t j
    change (∑ k,ordinaryRaw e f i a t k*star ((C:Matrix (Fin d) (Fin d) ℂ) k j)) =
      star (∑ k,star (ordinaryRaw e f i a t k)*(C:Matrix (Fin d) (Fin d) ℂ) k j)
    simp [star_sum,mul_comm]
  refine ⟨U,?_⟩
  dsimp only
  simp_rw [hUK]
  refine ⟨hΦ,?_⟩
  intro i
  have hr : (choiOf (Φ i)).rank=r i := by rw [hEC];simpa [E] using hR i
  have hh:=isLeast_kraus_size (Φ i) (kraus_completelyPositive (K i))
  rw [hr] at hh;exact hh

/-- Manuscript Theorem 1, second assertion. For Lebesgue-almost every COMPLEX raw array
(in independent real and imaginary coordinates) one invertible right factor normalizes
these very Kraus matrices to a jointly extreme operational instrument of the prescribed
least Kraus cardinalities. No postselection of unrelated matrices or strata. -/
theorem ae_raw_extreme_instrument_after_common_normalization {ι : Type*} [Fintype ι]
    (d : ℕ) (b r : ι→ℕ) (hd:0<d) (hb:∀ i,0<b i) (hn:d≤∑ i,b i*r i)
    (hs:∑ i,r i^2≤d^2) (hm:∀ i j,i≠j → b j=1 → r i≤b i*(d-r j))
    {n:ℕ} (e:GridVar b r d ≃ Fin n) :
    ∀ᵐ f:Fin n→ℝ, ∃ C:(Matrix (Fin d) (Fin d) ℂ)ˣ,
      let K:=fun i (a:Fin (r i))=>ordinaryRaw e f i a*(C:Matrix (Fin d) (Fin d) ℂ)
      (fun i=>krausMap (K i))∈(instrumentSet d b).extremePoints ℝ ∧
        ∀ i,IsLeast {m:ℕ|∃ T:Fin m→Matrix (Fin (b i)) (Fin d) ℂ,krausMap (K i)=krausMap T} (r i) := by
  classical
  filter_upwards [ae_full_raw_ranks d b r hd hb hn hs hm e] with f h
  exact raw_normalizable_of_rank_tests e f h

#print axioms ae_raw_extreme_instrument_after_common_normalization
#print axioms ae_nonzero_real_eval
#print axioms ae_full_raw_ranks
end RankClosure.Grid
