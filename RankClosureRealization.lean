module
public import RankClosureCoordinate
public import RankClosurePhysical
public import RankClosureUnivariate

@[expose] public section

/-! Unconditional complex Hermitian POVM realization of every numerical
admissible rank profile, including zero-rank tags. -/

namespace RankClosure
open Module Matrix Polynomial
open RankClosure.Univariate
open scoped BigOperators Matrix

/-- Generic ordered stack of a family of matrices. -/
def rowStack {R ι n : Type*} {r : ι → Type*} (F : ∀ i,Matrix (r i) n R) :
    Matrix (Σ i,r i) n R := fun a j => F a.1 a.2 j

theorem exists_physical_raw_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ι→ℕ) (hd : 0<d) (hr : ∀ i,r i≤d) (hfill : d≤∑ i,r i)
    (hp : ∀ i j,i≠j → r i+r j≤d) (hg : ∑ i,r i^2≤d^2) :
    ∃ K : ∀ i,Matrix (Fin (r i)) (Fin d) ℂ,
      Function.Injective (stackRows K).mulVec ∧
      Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ => ∑ i,(K i)ᴴ*H i*K i) := by
  classical
  obtain ⟨Xo,Yo,Lo,hLo⟩ := exists_integral_synthesis_test d r hd hr hp hg
  let E := Σ i,Fin (r i)
  let N := Fin d
  let Cc := CoeffCells (fun i => Fin (r i))
  obtain ⟨j⟩ : Nonempty (N ↪ E) := Function.Embedding.nonempty_of_card_le (by
    simpa [N,E,Fintype.card_sigma] using hfill)
  let S (i : ι) (a : Fin (r i)) (b : N) : ℝ := if (⟨i,a⟩ : E)=j b then 1 else 0
  let Xp (i : ι) : Matrix N (Fin (r i)) (Polynomial ℂ) := fun b a =>
    quadraticPath Complex.I (Xo i b a) (Yo i a b) (S i a b)
  let Yp (i : ι) : Matrix (Fin (r i)) N (Polynomial ℂ) := fun a b =>
    quadraticPath (-Complex.I) (Xo i b a) (Yo i a b) (S i a b)
  let A := synthMat Xp Yp
  let B := rowStack Yp
  let L : Matrix Cc (N×N) (Polynomial ℂ) := fun i t => Polynomial.C (Lo i t : ℂ)
  let M : Matrix N E (Polynomial ℂ) := fun a t => if t=j a then 1 else 0
  let φ := Int.castRingHom ℂ
  have hc : ((Lo*synthMat Xo Yo).map φ).det≠0 := by
    have hmap := φ.map_det (Lo*synthMat Xo Yo)
    rw [RingHom.mapMatrix_apply] at hmap
    rw [←hmap]
    change ((↑((Lo*synthMat Xo Yo).det) : ℂ) ≠ 0)
    exact_mod_cast hLo
  have htest : (atComplex (-Complex.I) (L*A)).det≠0 := by
    have heL : atComplex (-Complex.I) L=Lo.map φ := by
      ext i t; exact Polynomial.eval_C
    have heA : atComplex (-Complex.I) A=(synthMat Xo Yo).map φ := by
      ext b c
      change ((quadraticPath Complex.I _ _ _) * (quadraticPath (-Complex.I) _ _ _)).eval _ = _
      rw [Polynomial.eval_mul, quadraticPath_at_negI_left,quadraticPath_at_negI_right]
      exact (map_mul φ _ _).symm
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
  let K (i : ι) := atComplex (t:ℂ) (Yp i)
  refine ⟨K, htB, (synthMat_injective_iff _ _).mp ?_⟩
  have hh : synthMat (fun i => (K i)ᴴ) K=atComplex (t:ℂ) A := by
    ext ⟨a,b⟩ ⟨i,c,e⟩
    change star ((quadraticPath (-Complex.I) _ _ _).eval (t:ℂ)) * _ =
      (_*_ : Polynomial ℂ).eval (t:ℂ)
    rw [Polynomial.eval_mul]
    congr 1
    rw [← star_star ((Xp i a c).eval (t:ℂ))]
    apply congrArg star
    symm
    simpa only [Xp,Complex.ofReal_intCast] using
      quadraticPath_real_conjugacy (Xo i a c) (Yo i c a) (S i c a) t
  rw [hh]; exact htA

/-- Physical sufficiency theorem. In complex dimension d>0, every finite
integer profile satisfying total rank ≥d, pairwise sums ≤d, sum of squares
≤d² and individual ranks ≤d is attained by an extreme point of the *entire*
convex set of normalized positive operator-valued measurements. -/
theorem admissible_profile_realizes_extreme_povm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ι→ℕ) (hd : 0<d) (hr : ∀ i,r i≤d) (hfill : d≤∑ i,r i)
    (hp : ∀ i j,i≠j → r i+r j≤d) (hg : ∑ i,r i^2≤d^2) :
    ∃ E : ι → Matrix (Fin d) (Fin d) ℂ,
      E ∈ (povmSet ι (Fin d)).extremePoints ℝ ∧ ∀ i,(E i).rank=r i := by
  obtain ⟨K,hK,hprod⟩ := exists_physical_raw_frame d r hd hr hfill hp hg
  obtain ⟨C,hC,hR⟩ := raw_frame_realizes_extreme K hK hprod
  exact ⟨_,hC,fun i => (hR i).trans (Fintype.card_fin _)⟩

#print axioms rowStack
#print axioms exists_physical_raw_frame
#print axioms admissible_profile_realizes_extreme_povm
end RankClosure
