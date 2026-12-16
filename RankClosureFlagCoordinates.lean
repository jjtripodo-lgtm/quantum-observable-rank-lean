module
public import RankClosureFlagIncidence
public import RankClosureCoordinate

@[expose] public section

/-! Flagged synthesis matrices, integral witnesses for repeated coefficients. -/

namespace RankClosure
open Module LinearMap Matrix
open scoped BigOperators Matrix

abbrev flagCell {ι : Type*} {b : ι → ℕ} {r : ι → Type*}
    (c : CoeffCells (SlotU (b:=b) r)) : CoeffCells r := ⟨c.1.1,c.2⟩

noncomputable def repCells {R ι : Type*} [Zero R] [One R] (b : ι → ℕ) (r : ι→Type*) :
    Matrix (CoeffCells (SlotU (b:=b) r)) (CoeffCells r) R := by
  classical exact fun c d => if flagCell c=d then 1 else 0

theorem repCells_map {R S ι : Type*} [CommRing R] [CommRing S]
    (u : R →+* S) (b : ι→ℕ) (r : ι→Type*) :
    (repCells (R:=R) b r).map u=repCells b r := by
  classical
  ext c d
  change u (if flagCell c=d then 1 else 0)=(if flagCell c=d then 1 else 0)
  split <;> simp_all

theorem repCells_mulVec {R ι : Type*} [CommRing R] [Fintype ι] (b : ι→ℕ)
    (r : ι→Type*) [∀ i,Fintype (r i)] (h : CoeffCells r→R) :
    (repCells b r).mulVec h=fun c => h (flagCell c) := by
  classical
  funext c
  simp only [Matrix.mulVec,dotProduct,repCells,ite_mul,one_mul,zero_mul]
  simp

noncomputable def flagSynthMat {R ι n : Type*} [CommRing R] [Fintype ι] (b : ι→ℕ)
    {r : ι→Type*} [∀ i,Fintype (r i)] (X : ∀ t : FlagSlots b,Matrix n (r t.1) R)
    (Y : ∀ t : FlagSlots b,Matrix (r t.1) n R) : Matrix (n×n) (CoeffCells r) R :=
  synthMat X Y * repCells b r

theorem flagSynthMat_map {R S ι n : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (u : R →+* S) (b : ι→ℕ) {r : ι→Type*} [∀ i,Fintype (r i)]
    (X : ∀ t : FlagSlots b,Matrix n (r t.1) R) (Y : ∀ t : FlagSlots b,Matrix (r t.1) n R) :
    (flagSynthMat b X Y).map u = flagSynthMat b (fun t=>(X t).map u) (fun t=>(Y t).map u) := by
  classical unfold flagSynthMat; rw [Matrix.map_mul,synthMat_map,repCells_map]

theorem flagSynthMat_mulVec_apply {R ι n : Type*} [CommRing R] [Fintype ι] (b : ι→ℕ)
    {r : ι→Type*} [∀ i,Fintype (r i)] (X : ∀ t : FlagSlots b,Matrix n (r t.1) R)
    (Y : ∀ t : FlagSlots b,Matrix (r t.1) n R) (h : CoeffCells r→R) (i j : n) :
    ((flagSynthMat b X Y).mulVec h) (i,j) =
      (∑ t, X t * (Matrix.of (fun a a' => h ⟨t.1,a,a'⟩)) * Y t) i j := by
  unfold flagSynthMat
  rw [← mulVec_mulVec,repCells_mulVec,synthMat_mulVec_apply]

theorem flagSynthMat_injective_iff {R ι n : Type*} [CommRing R] [Fintype ι] {r : ι → Type*}
    [∀ i,Fintype (r i)] (b : ι→ℕ) (X : ∀ t : FlagSlots b,Matrix n (r t.1) R) (Y : ∀ t : FlagSlots b,Matrix (r t.1) n R) :
    Function.Injective (flagSynthMat b X Y).mulVec ↔
      Function.Injective (fun H : ∀ i,Matrix (r i) (r i) R => ∑ t,X t * H t.1 * Y t) := by
  constructor
  · intro h M N hMN
    let m : CoeffCells r → R := fun c => M c.1 c.2.1 c.2.2
    let n : CoeffCells r → R := fun c => N c.1 c.2.1 c.2.2
    have hm : m=n := h (by
      funext ⟨i,j⟩
      rw [flagSynthMat_mulVec_apply,flagSynthMat_mulVec_apply]
      exact congrArg (fun A : Matrix _ _ R => A i j) hMN)
    funext t i j
    exact congrFun hm ⟨t,i,j⟩
  · intro h m n hmn
    let M : ∀ i,Matrix (r i) (r i) R := fun t a b => m ⟨t,a,b⟩
    let N : ∀ i,Matrix (r i) (r i) R := fun t a b => n ⟨t,a,b⟩
    have he : M=N := h (by
      ext i j
      exact (flagSynthMat_mulVec_apply b X Y m i j).symm.trans
        ((congrFun hmn (i,j)).trans (flagSynthMat_mulVec_apply b X Y n i j)))
    funext ⟨t,i,j⟩
    exact congrFun (congrFun (congrFun he t) i) j

/-- Full finite-field split-frame result in literal matrix coordinates, with a
left inverse so transfer does not require a maximal-minor choice theorem. -/
theorem exists_split_flag_synthesis_left_inverse {K ι : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] (d : ℕ) (b r : ι → ℕ) (hb : ∀ i,0<b i)
    (hd : 0<d) (hr : ∀ i,r i≤d) (hp : ∀ i j,i≠j → b j=1 → r i+b i*r j≤b i*d)
    (hg : ∑ i,r i^2 ≤ d^2) (hq : 3≤Fintype.card K)
    (hsize : 4^Fintype.card (FlagSlots b)*((∏ i,(r i+1))*2^Fintype.card ι*(2*(d+1))) < Fintype.card K-1) :
    ∃ X : ∀ t : FlagSlots b,Matrix (Fin d) (Fin (r t.1)) K, ∃ Y : ∀ t : FlagSlots b,Matrix (Fin (r t.1)) (Fin d) K,
      ∃ L : Matrix (CoeffCells (fun i => Fin (r i))) (Fin d × Fin d) K,
        L*flagSynthMat (r:=fun i=>Fin (r i)) (n:=Fin d) b X Y = 1 := by
  classical
  let D := Fin d → K
  let U i := Fin (r i) → K
  obtain ⟨x,y,_,hin⟩ := exists_flag_split_frames (D:=D) b hb U (by simpa [D] using hd)
    (fun i => by simpa [D,U] using hr i) (fun i j hij hj => by simpa [D,U] using hp i j hij hj)
    (by simpa [D,U] using hg) hq (by simpa [D,U] using hsize)
  let X (i : FlagSlots b) := LinearMap.toMatrix' (x.comp (LinearMap.single K (SlotU (b:=b) U) i))
  let Y (i : FlagSlots b) := LinearMap.toMatrix' ((LinearMap.proj i).comp y)
  have hi : Function.Injective (flagSynthMat (r:=fun i=>Fin (r i)) (n:=Fin d) b X Y).mulVec := (flagSynthMat_injective_iff (r:=fun i=>Fin (r i)) (n:=Fin d) b _ _).mpr (by
    intro M N he
    let m (i : ι) := (M i).mulVecLin
    let n (i : ι) := (N i).mulVecLin
    have sc (B : ∀ i,Matrix (Fin (r i)) (Fin (r i)) K) :
        Matrix.mulVecLin (∑ t,X t*B t.1*Y t) =
          (x.comp (LinearMap.piMap (fun t : FlagSlots b => (B t.1).mulVecLin))).comp y := by
      rw [← sum_sandwich_eq]
      rw [show Matrix.mulVecLin (∑ t,X t*B t.1*Y t) = ∑ t,Matrix.mulVecLin (X t*B t.1*Y t) from
        map_sum (Matrix.toLin' : Matrix (Fin d) (Fin d) K ≃ₗ[K] _) _ _]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mulVecLin_mul]
      change ((Matrix.toLin' (LinearMap.toMatrix' _)) ∘ₗ (B i.1).mulVecLin) ∘ₗ
          (Matrix.toLin' (LinearMap.toMatrix' _)) = _
      simp only [Matrix.toLin'_toMatrix']
    have hn : m=n := hin ((sc M).symm.trans ((congrArg Matrix.mulVecLin he).trans (sc N)))
    funext i
    exact Matrix.toLin'.injective (congrFun hn i))
  obtain ⟨l,hl⟩ := (flagSynthMat (r:=fun i=>Fin (r i)) (n:=Fin d) b X Y).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨X,Y,l.toMatrix',?_⟩
  apply Matrix.toLin'.injective
  change Matrix.mulVecLin (l.toMatrix' * flagSynthMat (r:=fun i=>Fin (r i)) (n:=Fin d) b X Y) = Matrix.mulVecLin 1
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one]
  change (Matrix.toLin' (LinearMap.toMatrix' l)).comp _=_
  simpa only [Matrix.toLin'_toMatrix'] using hl


/-- Integral polarized matrices with an integral left tester having nonzero
determinant. Reduction mod a sufficiently large prime is used only as a witness,
not as a characteristic-zero linear-independence axiom. -/
theorem exists_flag_integral_synthesis_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (b r : ι → ℕ) (hb : ∀ i,0<b i) (hd : 0<d) (hr : ∀ i,r i≤d)
    (hp : ∀ i j,i≠j → b j=1 → r i+b i*r j≤b i*d) (hg : ∑ i,r i^2 ≤ d^2) :
    ∃ X : ∀ t : FlagSlots b,Matrix (Fin d) (Fin (r t.1)) ℤ, ∃ Y : ∀ t : FlagSlots b,Matrix (Fin (r t.1)) (Fin d) ℤ,
      ∃ L : Matrix (CoeffCells (fun i => Fin (r i))) (Fin d × Fin d) ℤ,
        (L*flagSynthMat (r:=fun i=>Fin (r i)) (n:=Fin d) b X Y).det≠0 := by
  classical
  let sz := 4^Fintype.card (FlagSlots b)*((∏ i,(r i+1))*2^Fintype.card ι*(2*(d+1)))
  obtain ⟨p,hpbig,hprime⟩ := Nat.exists_infinite_primes (sz+4)
  letI : Fact p.Prime := ⟨hprime⟩
  have hp3 : 3≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hpsz : sz < Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨X,Y,L,hL⟩ := exists_split_flag_synthesis_left_inverse (K:=ZMod p) d b r hb hd hr hp hg hp3 hpsz
  let lift (a : ZMod p) : ℤ := a.val
  let φ := Int.castRingHom (ZMod p)
  have hlift (a : ZMod p) : φ (lift a)=a := by simp [φ,lift]
  let X' i := (X i).map lift
  let Y' i := (Y i).map lift
  let L' := L.map lift
  have hX : (fun i : FlagSlots b => (X' i).map φ)=X := by funext i j k; exact hlift _
  have hY : (fun i : FlagSlots b => (Y' i).map φ)=Y := by funext i j k; exact hlift _
  have hL' : L'.map φ=L := by ext i j; exact hlift _
  refine ⟨X',Y',L',?_⟩
  intro hz
  have he := φ.map_det (L'*flagSynthMat (r:=fun i=>Fin (r i)) (n:=Fin d) b X' Y')
  rw [hz, map_zero, RingHom.mapMatrix_apply, Matrix.map_mul, flagSynthMat_map,
    hX,hY,hL',hL, Matrix.det_one] at he
  exact zero_ne_one he


#print axioms flagSynthMat_injective_iff
#print axioms exists_split_flag_synthesis_left_inverse
#print axioms exists_flag_integral_synthesis_test
end RankClosure
