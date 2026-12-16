import RankClosureGridLines

/-! Sharp coordinate grid for raw complex Kraus witnesses. Each independent real
or imaginary coordinate in tag i is an integer between 0 and 2 r_i + 1. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix Polynomial
open RankClosure.Univariate
open scoped Matrix BigOperators

theorem evalCmat {m n : Type*} (D : Matrix m n ℂ) (u : ℝ) :
    atComplex (u:ℂ) (D.map C)=D := by ext x y; exact Polynomial.eval_C

noncomputable def gridSynth {ι : Type*} [Fintype ι] {b r : ι→ℕ} {d : ℕ}
    (f : GridVar b r d→ℝ) := flagSynthMat (r:=fun i=>Fin (r i)) b (fun t=>(phys f t)ᴴ) (phys f)

theorem sharp_grid_from_real_frame {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (b r : ι→ℕ)
    (K : ∀ t : FlagSlots b,Matrix (Fin (r t.1)) (Fin d) ℂ)
    (hK : Function.Injective (stackRows K).mulVec)
    (hS : Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ=>∑ t,(K t)ᴴ*H t.1*K t)) :
    ∃ f : GridVar b r d→ℝ,
      (∀ z,∃ k : Fin (2*r z.1+2), f z=(k.val:ℝ)) ∧
      Function.Injective (stackRows (phys f)).mulVec ∧ Function.Injective (gridSynth f).mulVec := by
  classical
  let f₀ : GridVar b r d→ℝ := fun ⟨i,t,a,j,h⟩ => if h then (K ⟨i,t⟩ a j).im else (K ⟨i,t⟩ a j).re
  have hv : phys f₀=K := by
    funext t; ext a j
    exact Complex.re_add_im (K t a j)
  obtain ⟨M,hM⟩ := exists_left_test (stackRows K) hK
  obtain ⟨L,hL⟩ := exists_left_test (flagSynthMat (r:=fun i=>Fin (r i)) b (fun t=>(K t)ᴴ) K)
    ((flagSynthMat_injective_iff (r:=fun i=>Fin (r i)) b _ _).mpr hS)
  let good (f : GridVar b r d→ℝ) := (L*gridSynth f).det≠0 ∧ (M*stackRows (phys f)).det≠0
  have h₀ : good f₀ := by simp [good,gridSynth,hv,hL,hM]
  have step (f : GridVar b r d→ℝ) (hf : good f) (z : GridVar b r d) :
      ∃ k : Fin ((2*r z.1+1)+1), good (Function.update f z (k.val:ℝ)) := by
    let A := flagSynthMat (r:=fun i=>Fin (r i)) b
      (fun t=>(slotLine f z (-Complex.I) t).transpose) (slotLine f z Complex.I)
    let B := rowStack (slotLine f z Complex.I)
    let P := ((L.map C)*A).det
    let Q := ((M.map C)*B).det
    have evA (u : ℝ) : atComplex (u:ℂ) A=gridSynth (Function.update f z u) := by
      let φ := Polynomial.evalRingHom (u:ℂ)
      change (flagSynthMat (r:=fun i=>Fin (r i)) b _ _).map φ=_
      rw [flagSynthMat_map]
      congr 1
      · funext t; exact (slotLine_eval f z t u).2
      · funext t; exact (slotLine_eval f z t u).1
    have evB (u : ℝ) : atComplex (u:ℂ) B=stackRows (phys (Function.update f z u)) := by
      ext a j; exact congrFun (congrFun (slotLine_eval f z a.1 u).1 a.2) j
    have eP (u : ℝ) : P.eval (u:ℂ)=(L*gridSynth (Function.update f z u)).det := by
      change (Polynomial.evalRingHom (u:ℂ)) (((L.map C)*A).det)=_
      rw [RingHom.map_det]
      change (atComplex (u:ℂ) ((L.map C)*A)).det=_
      rw [atComplex_mul,evalCmat,evA]
    have eQ (u : ℝ) : Q.eval (u:ℂ)=(M*stackRows (phys (Function.update f z u))).det := by
      change (Polynomial.evalRingHom (u:ℂ)) (((M.map C)*B).det)=_
      rw [RingHom.map_det]
      change (atComplex (u:ℂ) ((M.map C)*B)).det=_
      rw [atComplex_mul,evalCmat,evB]
    have hnon : P*Q≠0 := by
      intro hz
      have he := congrArg (Polynomial.eval (f z:ℂ)) hz
      simp only [eval_mul,eval_zero,eP,eQ,Function.update_eq_self] at he
      exact (mul_ne_zero hf.1 hf.2) he
    have hP : P.natDegree≤2*r z.1 := by
      have h := degree_det_left_test A L (rowCost r (rowOf z)) (synthesis_column_degree f z)
      rw [sum_rowCost] at h; exact h
    have hQ : Q.natDegree≤1 := by
      have h := degree_det_left_test B M (fun j=>if j=z.2.2.2.1 then 1 else 0) (stack_column_degree f z)
      simpa using h
    obtain ⟨k,hk⟩ := exists_small_nonroot (P*Q) (2*r z.1+1) hnon (natDegree_mul_le.trans (Nat.add_le_add hP hQ))
    refine ⟨k,?_⟩
    change (L*gridSynth (Function.update f z (k.val:ℝ))).det≠0 ∧ (M*stackRows (phys (Function.update f z (k.val:ℝ)))).det≠0
    rw [←eP,←eQ]
    simpa only [eval_mul,mul_ne_zero_iff,Complex.ofReal_natCast] using hk
  obtain ⟨f,hf,hgrid⟩ := grid_all_coordinates (fun z : GridVar b r d=>2*r z.1+1) good f₀ h₀ step
  exact ⟨f,hgrid,injective_of_det_left_test _ _ hf.2,injective_of_det_left_test _ _ hf.1⟩

theorem bounded_gaussian_integer_raw_instrument {ι : Type*} [Fintype ι]
    (d : ℕ) (b r : ι→ℕ) (hd : 0<d) (hb : ∀ i,0<b i) (hn : d≤∑ i,b i*r i)
    (hs : ∑ i,r i^2≤d^2) (hm : ∀ i j,i≠j → b j=1 → r i≤b i*(d-r j)) :
    ∃ K : ∀ t : FlagSlots b,Matrix (Fin (r t.1)) (Fin d) ℂ,
      (∀ t a j, ∃ p q : Fin (2*r t.1+2),K t a j=(p.val:ℂ)+(q.val:ℂ)*Complex.I) ∧
      Function.Injective (stackRows K).mulVec ∧
      Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ=>∑ t,(K t)ᴴ*H t.1*K t) := by
  classical
  have hr (i : ι) : r i≤d := by
    have h := Finset.single_le_sum (fun j _=>Nat.zero_le (r j^2)) (Finset.mem_univ i)
    nlinarith [le_trans h hs]
  have hm' (i j : ι) (hij : i≠j) (hj : b j=1) : r i+b i*r j≤b i*d := by
    have h := hm i j hij hj
    have hh := Nat.mul_le_mul_left (b i) (hr j)
    rw [Nat.mul_sub] at h
    omega
  obtain ⟨K,hK,hS⟩ := exists_flag_physical_raw_frame d b r hb hd hr hn hm' hs
  obtain ⟨f,hg,hstack,hsyn⟩ := sharp_grid_from_real_frame d b r K hK hS
  refine ⟨phys f,?_,hstack,(flagSynthMat_injective_iff (r:=fun i=>Fin (r i)) b _ _).mp hsyn⟩
  intro t a j
  obtain ⟨p,hp⟩ := hg (varAt t a j false)
  obtain ⟨q,hq⟩ := hg (varAt t a j true)
  exact ⟨p,q,by simp only [phys,hp,hq,Complex.ofReal_natCast]⟩

#print axioms sharp_grid_from_real_frame
#print axioms bounded_gaussian_integer_raw_instrument
end RankClosure.Grid
