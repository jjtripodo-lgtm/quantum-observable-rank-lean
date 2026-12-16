module
public import RankClosureSplitExistence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

/-! Polynomial synthesis coordinates and modular integral witnesses. -/

namespace RankClosure
open Module LinearMap Matrix
open scoped BigOperators Matrix

abbrev CoeffCells {ι : Type*} (r : ι → Type*) := Σ i, r i × r i

/-- Integer-coefficient universal product-synthesis matrix. Rows record true
matrix entries; columns are distinct, tagged, ordered coefficient cells. -/
def synthMat {R ι n : Type*} [Mul R] {r : ι → Type*}
    (X : ∀ i, Matrix n (r i) R) (Y : ∀ i, Matrix (r i) n R) :
    Matrix (n × n) (CoeffCells r) R := fun a c => X c.1 a.1 c.2.1 * Y c.1 c.2.2 a.2

theorem synthMat_map {R S ι n : Type*} [CommRing R] [CommRing S] {r : ι → Type*}
    (u : R →+* S) (X : ∀ i,Matrix n (r i) R) (Y : ∀ i,Matrix (r i) n R) :
    (synthMat X Y).map u = synthMat (fun i => (X i).map u) (fun i => (Y i).map u) := by
  ext ij c
  exact map_mul u _ _

theorem synthMat_mulVec_apply {R ι n : Type*} [CommRing R] [Fintype ι] {r : ι → Type*}
    [∀ i,Fintype (r i)] (X : ∀ i,Matrix n (r i) R) (Y : ∀ i,Matrix (r i) n R)
    (h : CoeffCells r → R) (i j : n) :
    ((synthMat X Y).mulVec h) (i,j) =
      (∑ t, X t * (Matrix.of (fun a b => h ⟨t,a,b⟩)) * Y t) i j := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.mul_apply,
    Finset.sum_mul, synthMat, Fintype.sum_sigma, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.of_apply]
  ring

/-- Actual injectivity on coefficient tuples is precisely full column rank of
the universal synthesis matrix. This bridge is valid over arbitrary commutative
rings and includes repeated or zero-dimensional tags. -/
theorem synthMat_injective_iff {R ι n : Type*} [CommRing R] [Fintype ι] {r : ι → Type*}
    [∀ i,Fintype (r i)] (X : ∀ i,Matrix n (r i) R) (Y : ∀ i,Matrix (r i) n R) :
    Function.Injective (synthMat X Y).mulVec ↔
      Function.Injective (fun H : ∀ i,Matrix (r i) (r i) R => ∑ i,X i * H i * Y i) := by
  constructor
  · intro h M N hMN
    let m : CoeffCells r → R := fun c => M c.1 c.2.1 c.2.2
    let n : CoeffCells r → R := fun c => N c.1 c.2.1 c.2.2
    have hm : m=n := h (by
      funext ⟨i,j⟩
      rw [synthMat_mulVec_apply,synthMat_mulVec_apply]
      exact congrArg (fun A : Matrix _ _ R => A i j) hMN)
    funext t i j
    exact congrFun hm ⟨t,i,j⟩
  · intro h m n hmn
    let M : ∀ i,Matrix (r i) (r i) R := fun t a b => m ⟨t,a,b⟩
    let N : ∀ i,Matrix (r i) (r i) R := fun t a b => n ⟨t,a,b⟩
    have he : M=N := h (by
      ext i j
      exact (synthMat_mulVec_apply X Y m i j).symm.trans
        ((congrFun hmn (i,j)).trans (synthMat_mulVec_apply X Y n i j)))
    funext ⟨t,i,j⟩
    exact congrFun (congrFun (congrFun he t) i) j

/-- Full finite-field split-frame result in literal matrix coordinates, with a
left inverse so transfer does not require a maximal-minor choice theorem. -/
theorem exists_split_synthesis_left_inverse {K ι : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] (d : ℕ) (r : ι → ℕ)
    (hd : 0<d) (hr : ∀ i,r i≤d) (hp : ∀ i j,i≠j → r i+r j≤d)
    (hg : ∑ i,r i^2 ≤ d^2) (hq : 3≤Fintype.card K)
    (hsize : 4^Fintype.card ι*((∏ i,(r i+1))*2^Fintype.card ι*(2*(d+1))) < Fintype.card K-1) :
    ∃ X : ∀ i,Matrix (Fin d) (Fin (r i)) K, ∃ Y : ∀ i,Matrix (Fin (r i)) (Fin d) K,
      ∃ L : Matrix (CoeffCells (fun i => Fin (r i))) (Fin d × Fin d) K,
        L*synthMat X Y = 1 := by
  classical
  let D := Fin d → K
  let U i := Fin (r i) → K
  obtain ⟨x,y,_,hin⟩ := exists_split_frames (D:=D) U (by simpa [D] using hd)
    (fun i => by simpa [D,U] using hr i) (fun i j hij => by simpa [D,U] using hp i j hij)
    (by simpa [D,U] using hg) hq (by simpa [D,U] using hsize)
  let X (i : ι) := LinearMap.toMatrix' (x.comp (LinearMap.single K U i))
  let Y (i : ι) := LinearMap.toMatrix' ((LinearMap.proj i).comp y)
  have hi : Function.Injective (synthMat X Y).mulVec := (synthMat_injective_iff _ _).mpr (by
    intro M N he
    let m (i : ι) := (M i).mulVecLin
    let n (i : ι) := (N i).mulVecLin
    have sc (B : ∀ i,Matrix (Fin (r i)) (Fin (r i)) K) :
        Matrix.mulVecLin (∑ i,X i*B i*Y i) =
          (x.comp (LinearMap.piMap (fun i => (B i).mulVecLin))).comp y := by
      rw [← sum_sandwich_eq]
      rw [show Matrix.mulVecLin (∑ i,X i*B i*Y i) = ∑ i,Matrix.mulVecLin (X i*B i*Y i) from
        map_sum (Matrix.toLin' : Matrix (Fin d) (Fin d) K ≃ₗ[K] _) _ _]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mulVecLin_mul]
      change ((Matrix.toLin' (LinearMap.toMatrix' _)) ∘ₗ (B i).mulVecLin) ∘ₗ
          (Matrix.toLin' (LinearMap.toMatrix' _)) = _
      simp only [Matrix.toLin'_toMatrix']
    have hn : m=n := hin ((sc M).symm.trans ((congrArg Matrix.mulVecLin he).trans (sc N)))
    funext i
    exact Matrix.toLin'.injective (congrFun hn i))
  obtain ⟨l,hl⟩ := (synthMat X Y).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨X,Y,l.toMatrix',?_⟩
  apply Matrix.toLin'.injective
  change Matrix.mulVecLin (l.toMatrix' * synthMat X Y) = Matrix.mulVecLin 1
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one]
  change (Matrix.toLin' (LinearMap.toMatrix' l)).comp _=_
  simpa only [Matrix.toLin'_toMatrix'] using hl


/-- Integral polarized matrices with an integral left tester having nonzero
determinant. Reduction mod a sufficiently large prime is used only as a witness,
not as a characteristic-zero linear-independence axiom. -/
theorem exists_integral_synthesis_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ι → ℕ) (hd : 0<d) (hr : ∀ i,r i≤d)
    (hp : ∀ i j,i≠j → r i+r j≤d) (hg : ∑ i,r i^2 ≤ d^2) :
    ∃ X : ∀ i,Matrix (Fin d) (Fin (r i)) ℤ, ∃ Y : ∀ i,Matrix (Fin (r i)) (Fin d) ℤ,
      ∃ L : Matrix (CoeffCells (fun i => Fin (r i))) (Fin d × Fin d) ℤ,
        (L*synthMat X Y).det≠0 := by
  classical
  let sz := 4^Fintype.card ι*((∏ i,(r i+1))*2^Fintype.card ι*(2*(d+1)))
  obtain ⟨p,hpbig,hprime⟩ := Nat.exists_infinite_primes (sz+4)
  letI : Fact p.Prime := ⟨hprime⟩
  have hp3 : 3≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hpsz : sz < Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨X,Y,L,hL⟩ := exists_split_synthesis_left_inverse (K:=ZMod p) d r hd hr hp hg hp3 hpsz
  let lift (a : ZMod p) : ℤ := a.val
  let φ := Int.castRingHom (ZMod p)
  have hlift (a : ZMod p) : φ (lift a)=a := by simp [φ,lift]
  let X' i := (X i).map lift
  let Y' i := (Y i).map lift
  let L' := L.map lift
  have hX : (fun i => (X' i).map φ)=X := by funext i j k; exact hlift _
  have hY : (fun i => (Y' i).map φ)=Y := by funext i j k; exact hlift _
  have hL' : L'.map φ=L := by ext i j; exact hlift _
  refine ⟨X',Y',L',?_⟩
  intro hz
  have he := φ.map_det (L'*synthMat X' Y')
  rw [hz, map_zero, RingHom.mapMatrix_apply, Matrix.map_mul, synthMat_map,
    hX,hY,hL',hL, Matrix.det_one] at he
  exact zero_ne_one he

#print axioms synthMat
#print axioms synthMat_map
#print axioms synthMat_mulVec_apply
#print axioms synthMat_injective_iff
#print axioms exists_split_synthesis_left_inverse
#print axioms exists_integral_synthesis_test
end RankClosure
