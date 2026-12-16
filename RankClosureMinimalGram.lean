module
public import RankClosurePhysical
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-! Minimal-row Gram factorization, retaining the true numerical rank. -/

namespace RankClosure
open Matrix LinearMap Module
open scoped Matrix ComplexOrder BigOperators

/-- Every positive square matrix can be factored using exactly its actual rank
many rows, and the resulting map admits a right inverse. Includes the zero
effect without manufacturing a positive-rank label. -/
theorem exists_minimal_gram {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    ∃ K : Matrix (Fin A.rank) n ℂ, A=Kᴴ*K ∧
      ∃ R : Matrix n (Fin A.rank) ℂ,K*R=1 := by
  classical
  open scoped MatrixOrder in
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hB' : A=Bᴴ*B := hB
  have hr : B.rank=A.rank := by rw [hB',Matrix.rank_conjTranspose_mul_self]
  let E := B.mulVecLin.range
  let D := Fin A.rank → ℂ
  let e : D ≃ₗ[ℂ] E := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi,Fintype.card_fin]; exact hr.symm)
  let l := B.mulVecLin.range.subtype.comp e.toLinearMap
  let f := e.symm.toLinearMap.comp B.mulVecLin.rangeRestrict
  let L := LinearMap.toMatrix' l
  let F := LinearMap.toMatrix' f
  have hBF : B=L*F := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    change B.mulVecLin=(Matrix.toLin' (LinearMap.toMatrix' l)).comp (Matrix.toLin' (LinearMap.toMatrix' f))
    rw [Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro v
    change _= (((e (e.symm (B.mulVecLin.rangeRestrict v))) : E) : (n → ℂ))
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have linj : Function.Injective L.mulVec := by
    change Function.Injective (Matrix.toLin' (LinearMap.toMatrix' l))
    rw [Matrix.toLin'_toMatrix']
    exact Subtype.val_injective.comp e.injective
  have fsurj : Function.Surjective F.mulVecLin := by
    change Function.Surjective (Matrix.toLin' (LinearMap.toMatrix' f))
    rw [Matrix.toLin'_toMatrix']
    exact e.symm.surjective.comp B.mulVecLin.surjective_rangeRestrict
  obtain ⟨u,hu⟩ := exists_whitener (Lᴴ*L) (Matrix.PosDef.conjTranspose_mul_self L linj)
  let U : Matrix (Fin A.rank) (Fin A.rank) ℂ := u
  let W : Matrix (Fin A.rank) (Fin A.rank) ℂ := ↑u⁻¹
  have hu' : Uᴴ*(Lᴴ*L)*U=1 := hu
  have hUW : U*W=1 := u.mul_inv
  have hG : Lᴴ*L=Wᴴ*W := calc
    _ = (U*W)ᴴ*(Lᴴ*L)*(U*W) := by rw [hUW]; simp
    _ = Wᴴ*(Uᴴ*(Lᴴ*L)*U)*W := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Wᴴ*W := by rw [hu',Matrix.mul_one]
  obtain ⟨g,hg⟩ := F.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr fsurj)
  let G := LinearMap.toMatrix' g
  have hFG : F*G=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change F.mulVecLin.comp (Matrix.toLin' (LinearMap.toMatrix' g))=_
    rwa [Matrix.toLin'_toMatrix']
  refine ⟨W*F,?_,G*U,?_⟩
  · calc
      A = (L*F)ᴴ*(L*F) := by nth_rw 1 [hB']; rw [← hBF]
      _ = Fᴴ*(Lᴴ*L)*F := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (W*F)ᴴ*(W*F) := by rw [hG]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  · calc
      W*F*(G*U)=W*(F*G)*U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hFG,Matrix.mul_one]; exact u.inv_mul

#print axioms exists_minimal_gram
end RankClosure
