module
public import RankClosureRealization
public import RankClosureFlagCoordinates

@[expose] public section

/-! Specialization of polarized, shared-coefficient products to a physical
complex array with a sufficiently large joint stack for normalization. -/

namespace RankClosure
open Module Matrix Polynomial
open RankClosure.Univariate
open scoped BigOperators Matrix

theorem exists_flag_physical_raw_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (b r : ι→ℕ) (hb : ∀ i,0<b i) (hd : 0<d) (hr : ∀ i,r i≤d) (hfill : d≤∑ i,b i*r i)
    (hp : ∀ i j,i≠j → b j=1 → r i+b i*r j≤b i*d) (hg : ∑ i,r i^2≤d^2) :
    ∃ K : ∀ t : FlagSlots b,Matrix (Fin (r t.1)) (Fin d) ℂ,
      Function.Injective (stackRows K).mulVec ∧
      Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ => ∑ t,(K t)ᴴ*H t.1*K t) := by
  classical
  obtain ⟨Xo,Yo,Lo,hLo⟩ := exists_flag_integral_synthesis_test d b r hb hd hr hp hg
  let E := Σ t : FlagSlots b,Fin (r t.1)
  let N := Fin d
  let Cc := CoeffCells (fun i => Fin (r i))
  obtain ⟨j⟩ : Nonempty (N ↪ E) := Function.Embedding.nonempty_of_card_le (by
    simpa [N,E,Fintype.card_sigma,Fintype.sum_sigma] using hfill)
  let S (i : FlagSlots b) (a : Fin (r i.1)) (b : N) : ℝ := if (⟨i,a⟩ : E)=j b then 1 else 0
  let Xp (i : FlagSlots b) : Matrix N (Fin (r i.1)) (Polynomial ℂ) := fun b a =>
    quadraticPath Complex.I (Xo i b a) (Yo i a b) (S i a b)
  let Yp (i : FlagSlots b) : Matrix (Fin (r i.1)) N (Polynomial ℂ) := fun a b =>
    quadraticPath (-Complex.I) (Xo i b a) (Yo i a b) (S i a b)
  let A := flagSynthMat (r:=fun i=>Fin (r i)) b Xp Yp
  let B := rowStack Yp
  let L : Matrix Cc (N×N) (Polynomial ℂ) := fun i t => Polynomial.C (Lo i t : ℂ)
  let M : Matrix N E (Polynomial ℂ) := fun a t => if t=j a then 1 else 0
  let φ := Int.castRingHom ℂ
  have hc : ((Lo*flagSynthMat (r:=fun i=>Fin (r i)) b Xo Yo).map φ).det≠0 := by
    have hmap := φ.map_det (Lo*flagSynthMat (r:=fun i=>Fin (r i)) b Xo Yo)
    rw [RingHom.mapMatrix_apply] at hmap
    rw [←hmap]
    change ((↑((Lo*flagSynthMat (r:=fun i=>Fin (r i)) b Xo Yo).det) : ℂ) ≠ 0)
    exact_mod_cast hLo
  have htest : (atComplex (-Complex.I) (L*A)).det≠0 := by
    have heL : atComplex (-Complex.I) L=Lo.map φ := by
      ext i t; exact Polynomial.eval_C
    have heA : atComplex (-Complex.I) A=(flagSynthMat (r:=fun i=>Fin (r i)) b Xo Yo).map φ := by
      let ψ := Polynomial.evalRingHom (-Complex.I)
      change (flagSynthMat (r:=fun i=>Fin (r i)) b Xp Yp).map ψ=_
      rw [flagSynthMat_map,flagSynthMat_map]
      congr 1
      · ext i a c
        exact (quadraticPath_at_negI_left _ _ _).trans (by simp [φ])
      · ext i a c
        exact (quadraticPath_at_negI_right _ _ _).trans (by simp [φ])
    rw [atComplex_mul,heL,heA,← Matrix.map_mul]
    exact hc
  have hstack : atComplex 0 (M*B) = 1 := by
    rw [atComplex_mul]
    ext a b
    rw [Matrix.mul_apply,Finset.sum_eq_single (j a)]
    · change (if j a=j a then (1 : Polynomial ℂ) else 0).eval 0 *
          (quadraticPath (-Complex.I) _ _ (S (j a).1 (j a).2 b)).eval 0 = _
      rw [if_pos rfl, Polynomial.eval_one,one_mul,quadraticPath_at_zero]
      dsimp only [S]
      by_cases hab : a=b
      · subst b; simp
      · rw [if_neg (by exact fun eq => hab (j.injective eq))]
        simp [hab]
    · intro v _ hv
      change (if v=j a then (1 : Polynomial ℂ) else 0).eval 0 * _ = 0
      simp [hv]
    · simp
  have hs : (atComplex 0 (M*B)).det ≠ 0 := by rw [hstack,Matrix.det_one]; exact one_ne_zero
  obtain ⟨t,htA,htB⟩ := common_real_injective_of_left_test A B L M (-Complex.I) 0 htest hs
  let K (i : FlagSlots b) := atComplex (t:ℂ) (Yp i)
  refine ⟨K, htB, (flagSynthMat_injective_iff (r:=fun i=>Fin (r i)) b _ _).mp ?_⟩
  have hh : flagSynthMat (r:=fun i=>Fin (r i)) b (fun i => (K i)ᴴ) K=atComplex (t:ℂ) A := by
    let ψ := Polynomial.evalRingHom (t:ℂ)
    change _=(flagSynthMat (r:=fun i=>Fin (r i)) b Xp Yp).map ψ
    rw [flagSynthMat_map]
    congr 1
    ext i k a
    change star ((Yp i a k).eval (t:ℂ)) = (Xp i k a).eval (t:ℂ)
    rw [← star_star ((Xp i k a).eval (t:ℂ))]
    apply congrArg star
    symm
    simpa only [Xp,Complex.ofReal_intCast] using
      quadraticPath_real_conjugacy (Xo i k a) (Yo i a k) (S i a k) t
  rw [hh]; exact htA


#print axioms exists_flag_physical_raw_frame
end RankClosure
