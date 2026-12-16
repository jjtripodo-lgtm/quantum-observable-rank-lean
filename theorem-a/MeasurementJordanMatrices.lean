import MeasurementJordanBlocks
import MeasurementTraceDual
/-! Actual matrix block frames and the common resolution of the identity. -/
open scoped Matrix BigOperators
open Matrix Module
namespace QuantumPublicationTargets.BlockFrames
open QuantumPublicationMeasurement.Jordan
variable {U : Type*} [Fintype U] [DecidableEq U]
abbrev E (U : Type*) [Fintype U] := EuclideanSpace ℂ U
abbrev Sub (U : Type*) [Fintype U] := Submodule ℂ (E U)

noncomputable def frame (K : Sub U) : Matrix U (Fin (finrank ℂ K)) ℂ :=
  fun i j => ((stdOrthonormalBasis ℂ K j : K) : E U) i

omit [DecidableEq U] in
theorem frame_isometry (K : Sub U) : (frame K)ᴴ * frame K = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
  have h := orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ K).orthonormal i j
  change inner ℂ ((stdOrthonormalBasis ℂ K i : K) : E U) ((stdOrthonormalBasis ℂ K j : K) : E U) = _ at h
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  exact Eq.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)) h

omit [DecidableEq U] in
theorem frame_projection (K : Sub U) (v : E U) :
    (frame K*(frame K)ᴴ) *ᵥ (WithLp.ofLp v) = WithLp.ofLp (K.starProjection v) := by
  classical
  let b := stdOrthonormalBasis ℂ K
  have h := b.orthogonalProjection_apply_eq_sum v
  apply funext
  intro i
  let ev : K →ₗ[ℂ] ℂ := (LinearMap.proj i).comp ((WithLp.linearEquiv 2 ℂ _).toLinearMap.comp K.subtype)
  have he := congrArg ev h
  simp only [map_sum,map_smul] at he
  rw [← mulVec_mulVec]
  apply Eq.trans _ he.symm
  change (∑ j, frame K i j * ((frame K)ᴴ *ᵥ WithLp.ofLp v) j) =
    ∑ j, inner ℂ ((b j : K) : E U) v * frame K i j
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  change (∑ u, star (frame K u j) * v u) = ∑ u, v u * star (frame K u j)
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem frame_intertwines (A : Sq U) (K : Sub U) (h : Invariant A.toEuclideanLin K) :
    A*frame K = frame K*((frame K)ᴴ*A*frame K) := by
  let X := frame K
  have hproj : X*Xᴴ*(A*X) = A*X := by
    ext i j
    let v : E U := A.toEuclideanLin ((stdOrthonormalBasis ℂ K j : K) : E U)
    have hv : v ∈ K := h _ (stdOrthonormalBasis ℂ K j).property
    have hz := frame_projection K v
    rw [K.starProjection_eq_self_iff.mpr hv] at hz
    exact congrFun hz i
  calc
    _ = X*Xᴴ*(A*X) := hproj.symm
    _ = _ := by simp only [X,Matrix.mul_assoc]

theorem jordan_resolution (S T : Sq U) (hs : S.IsHermitian) (hs2 : S*S=1)
    (ht : T.IsHermitian) (ht2 : T*T=1) :
    ∃ F : Finset (Sub U), (∀ K ∈ F, finrank ℂ K ≤ 2 ∧
      S*frame K = frame K*((frame K)ᴴ*S*frame K) ∧
      T*frame K = frame K*((frame K)ᴴ*T*frame K)) ∧
      ∑ K : F, frame K.val*(frame K.val)ᴴ = 1 := by
  classical
  have inv (A : Sq U) (h : A*A=1) (x : E U) : A.toEuclideanLin (A.toEuclideanLin x) = x := by
    apply (WithLp.ofLp_injective 2)
    change A *ᵥ (A *ᵥ (WithLp.ofLp x)) = _
    rw [mulVec_mulVec,h,one_mulVec]
  obtain ⟨F,hF,hb,ho⟩ := jordan_blocks_in S.toEuclideanLin T.toEuclideanLin
    (isSymmetric_toEuclideanLin_iff.mpr hs) (isSymmetric_toEuclideanLin_iff.mpr ht)
    (inv S hs2) (inv T ht2) ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
  refine ⟨F,fun K hK => ⟨(hb K hK).2.1,frame_intertwines _ _ (hb K hK).2.2.1,
    frame_intertwines _ _ (hb K hK).2.2.2⟩,?_⟩
  let V : F → Sub U := fun j => j.val
  have hf : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun i j hn => Submodule.isOrtho_iff_le.mpr <|
      ho _ i.property _ j.property (fun h => hn (Subtype.ext h))
  have htop : iSup V = ⊤ := by
    rw [← hF]
    apply le_antisymm
    · exact iSup_le fun i => Finset.le_sup (f:=id) i.property
    · exact Finset.sup_le (fun i hi => le_iSup V ⟨i,hi⟩)
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [sum_mulVec,one_mulVec]
  have h := hf.sum_projection_of_mem_iSup (WithLp.toLp 2 v) (by rw [htop]; trivial)
  have he := congrArg (WithLp.linearEquiv 2 ℂ _) h
  rw [map_sum] at he
  apply Eq.trans _ he
  apply Finset.sum_congr rfl
  intro i _
  exact frame_projection i.val (WithLp.toLp 2 v)

#print axioms frame_projection
#print axioms jordan_resolution
end QuantumPublicationTargets.BlockFrames
