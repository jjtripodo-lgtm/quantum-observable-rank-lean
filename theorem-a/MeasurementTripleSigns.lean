import MeasurementSectorGeometry
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.TripleSigns
open MatrixSeparator SupportComplement ExposedCriterion ExposedSystem
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev sg (a b c : Bool) : Fin 3→Bool := ![a,b,c]
theorem enumerate (s : Fin 3→Bool) : s=sg (s 0) (s 1) (s 2) := by funext i;fin_cases i <;> rfl

noncomputable def prices (Y Z W : Sq V) : Fin 3→Sq V :=
  ![(1/2:ℝ) • (Y+Z), (1/2:ℝ) • (Y+W), (1/2:ℝ) • (Z+W)]
def switch {M:Type*} [AddGroup M] (Y Z W X : M) (a b c:Bool) : M :=
  match a,b,c with
  | false,false,false => -X | false,false,true => -Y | false,true,false => -Z | false,true,true => W
  | true,false,false => -W | true,false,true => Z | true,true,false => Y | true,true,true => X

omit [Fintype V] [DecidableEq V] in
theorem price_eval (Y Z W : Sq V) (a b c:Bool) :
    signSum (sg a b c) (prices Y Z W)=switch Y Z W (Y+Z+W) a b c := by
  cases a <;> cases b <;> cases c <;> simp [signSum,Fin.sum_univ_three,sg,prices,switch,signed] <;> module

def frame (Y Z PW MW EX : Sq V) (s : Fin 3→Bool) : Sq V :=
  match s 0,s 1,s 2 with
  | false,false,false => EX | false,false,true => 1+Y | false,true,false => 1+Z | false,true,true => PW
  | true,false,false => MW | true,false,true => 1-Z | true,true,false => 1-Y | true,true,true => 0

theorem symmPSD (Y : Sq V) (hh : Y.IsHermitian) (hu:Y*Y=1):
    (1+Y).PosSemidef ∧ (1-Y).PosSemidef := by
  have aux (S:Sq V) (hs:S.IsHermitian) (hr:S*S=1) : (1+S).PosSemidef := by
    have eq : (1+S)ᴴ*(1+S)=(2:ℝ) • (1+S) := by
      simp only [conjTranspose_add,conjTranspose_one,hs.eq,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hr]
      module
    have pp: (0:Sq V)≤(2:ℝ)•(1+S) := eq ▸ (posSemidef_conjTranspose_mul_self (1+S)).nonneg
    have z : (0:Sq V)≤(1/2:ℝ)•((2:ℝ)•(1+S)) := smul_nonneg (by norm_num) pp
    simpa only [smul_smul,one_div,inv_mul_cancel₀ (by norm_num: (2:ℝ)≠0),one_smul] using z.posSemidef
  exact ⟨aux Y hh hu,by simpa only [← sub_eq_add_neg] using aux (-Y) hh.neg (by simp [hu])⟩

theorem symmetry_expose (Y : Sq V) (hu:Y*Y=1) :
  (1-Y)*Y= -(1-Y) ∧ (1+Y)*(-Y)= -(1+Y) := by
  simp [Matrix.sub_mul,Matrix.add_mul,hu,add_comm]

theorem row_eval {N:Type*} [AddCommGroup N] (z:Fin 3→N) (a b c:Bool) :
    signSum (sg a b c) z = signed a (z 0)+signed b (z 1)+signed c (z 2) := by
  simp [signSum,Fin.sum_univ_three,sg]

theorem row_rank (Y Z PW MW EX : Sq V)
    (hw:∀v:V→ℂ,PW*ᵥv=0→MW*ᵥv=0→EX*ᵥv=0→v=0) :
    separatingRows (frame Y Z PW MW EX) := by
  intro z hz
  let y:=z 0+z 1-z 2
  let zz:=z 0-z 1+z 2
  let w:= -z 0+z 1+z 2
  let x:=z 0+z 1+z 2
  have fy : (1-Y)*ᵥy=0 := by
    simpa [frame,sg,row_eval,signed,y,sub_eq_add_neg] using hz (sg true true false)
  have ny : (1+Y)*ᵥy=0 := by
    have k:=hz (sg false false true)
    rw [row_eval] at k
    change (1+Y)*ᵥ(-z 0+-z 1+z 2)=0 at k
    rw [show -z 0+-z 1+z 2= -y by dsimp [y]; abel,Matrix.mulVec_neg,neg_eq_zero] at k
    exact k
  have fz : (1-Z)*ᵥzz=0 := by
    simpa [frame,sg,row_eval,signed,zz,sub_eq_add_neg] using hz (sg true false true)
  have nz : (1+Z)*ᵥzz=0 := by
    have k:=hz (sg false true false)
    rw [row_eval] at k
    change (1+Z)*ᵥ(-z 0+z 1+-z 2)=0 at k
    rw [show -z 0+z 1+-z 2= -zz by dsimp [zz]; abel,Matrix.mulVec_neg,neg_eq_zero] at k
    exact k
  have aux (A : Sq V) (v:V→ℂ) (h:(1-A)*ᵥv=0) (h':(1+A)*ᵥv=0) : v=0 := by
    rw [sub_mulVec,one_mulVec] at h
    rw [add_mulVec,one_mulVec] at h'
    funext j
    have a:=congrFun h j;have a':=congrFun h' j
    change v j-(A*ᵥv) j=0 at a
    change v j+(A*ᵥv) j=0 at a'
    change v j=0
    linear_combination (1/2:ℂ)*a+(1/2:ℂ)*a'
  have hy := aux _ _ fy ny
  have hz' := aux _ _ fz nz
  have key : x=w := by
    dsimp [x,w,y,zz] at *
    linear_combination hy+hz'
  have xx:EX*ᵥw=0 := by
    have q:=hz (sg false false false)
    rw [row_eval] at q
    change EX*ᵥ(-z 0+-z 1+-z 2)=0 at q
    rw [show -z 0+-z 1+-z 2= -x by dsimp [x];abel,Matrix.mulVec_neg,neg_eq_zero,key] at q
    exact q
  have vv : w=0 := hw w (by simpa [frame,sg,row_eval,w,signed] using hz (sg false true true)) (by
    have q:=hz (sg true false false)
    rw [row_eval] at q; change MW*ᵥ(z 0+-z 1+-z 2)=0 at q
    rw [show z 0+-z 1+-z 2= -w by dsimp [w];abel,Matrix.mulVec_neg,neg_eq_zero] at q
    exact q) xx
  intro i
  funext j
  have a:=congrFun hy j;have b:=congrFun hz' j;have c:=congrFun vv j
  change z 0 j+z 1 j-z 2 j=0 at a
  change z 0 j-z 1 j+z 2 j=0 at b
  change -z 0 j+z 1 j+z 2 j=0 at c
  change z i j=0
  fin_cases i
  · change z 0 j=0; linear_combination (1/2:ℂ)*a+(1/2:ℂ)*b
  · change z 1 j=0; linear_combination (1/2:ℂ)*a+(1/2:ℂ)*c
  · change z 2 j=0; linear_combination (1/2:ℂ)*b+(1/2:ℂ)*c

#print axioms row_rank
end QuantumPublicationTargets.TripleSigns
