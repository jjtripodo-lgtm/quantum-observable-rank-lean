import MeasurementCodeExtraction
/-! The exact radial Pauli experiment is physically valid, and is
incompatible strictly beyond w=1/√2 on every isometric logical plane. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology
open Matrix
namespace QuantumPublicationTargets.PauliBank
open LogicalQubit TraceDual Transport Bell BoundaryDual MatrixSeparator ConeSeparation
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def w : ℝ := Real.sqrt (1/2)
theorem w_sq : w^2=1/2 := Real.sq_sqrt (by norm_num)
theorem w_pos : 0<w := Real.sqrt_pos.mpr (by norm_num)
theorem w_lt_one : w<1 := by nlinarith [w_sq]
def raw : Fin 2 → Sq (Fin 2) := ![sx,sz]
def bank (X : Matrix V (Fin 2) ℂ) : Fin 2→Sq V := fun i => lift X (raw i)

theorem raw_dual : feasible ((1:Sq (Fin 2)),fun i => (-w) • raw i) := by
  obtain ⟨hx,hz,hxx,hzz,hxz⟩:=pauli_laws
  have pH (b : Bool) : (w • (if b then sx+sz else sx-sz)).IsHermitian := by
    cases b
    · exact (hx.sub hz).smul (show IsSelfAdjoint w from rfl)
    · exact (hx.add hz).smul (show IsSelfAdjoint w from rfl)
  have pp (b : Bool) : (w • (if b then sx+sz else sx-sz))*(w • (if b then sx+sz else sx-sz))=1 := by
    have eq (b : Bool) : (if b then sx+sz else sx-sz)*(if b then sx+sz else sx-sz) = 2 • (1:Sq (Fin 2)) := by
      have hn : sx*sz= -(sz*sx) := eq_neg_of_add_eq_zero_left hxz
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
        Matrix.mul_sub,hxx,hzz,hn] <;> abel
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,w_sq,eq]
    module
  have hp := symmetry_bounds _ (pH true) (pp true)
  have hm := symmetry_bounds _ (pH false) (pp false)
  simp only [Bool.false_eq_true,↓reduceIte,smul_add,smul_sub] at hp hm
  refine ⟨isHermitian_one, ?_,?_⟩
  · intro i
    fin_cases i <;> first | exact hx.smul rfl | exact hz.smul rfl
  · intro s
    change (1 + ∑ i, signed (s i) ((-w) • raw i)).PosSemidef
    rw [Fin.sum_univ_two]
    cases h : s 0 <;> cases g : s 1 <;> simp only [signed,raw,Matrix.cons_val_zero,
      Matrix.cons_val_one,Bool.false_eq_true,↓reduceIte,neg_smul,neg_neg]
    · exact hp.1
    · simpa only [sub_eq_add_neg] using hm.1
    · simpa only [sub_eq_add_neg,neg_add_rev,neg_neg,add_comm] using hm.2
    · simpa only [sub_eq_add_neg,neg_add_rev,add_comm] using hp.2

theorem raw_incompatible {t : ℝ} (ht : w<t) : ¬compatible (radial raw t) := by
  intro hc
  have hh := objective_parent _ raw_dual _ hc
  have calcH : objective ((1:Sq (Fin 2)),fun i => (-w) • raw i) (radial raw t) = 2-4*w*t := by
    simp [objective,pairing,radial,raw,Fin.sum_univ_two,
      trace_smul,pauli_laws.2.2.1,pauli_laws.2.2.2.1]
    ring
  rw [calcH] at hh
  nlinarith [mul_pos w_pos (sub_pos.mpr ht),w_sq]

theorem bank_incompatible (X : Matrix V (Fin 2) ℂ) (hX : Xᴴ*X=1) {t:ℝ} (ht : w<t) :
    ¬compatible (radial (bank X) t) := by
  intro hc
  have hz := compatible_of_positive_unital (compressHom X)
    (fun P h => positive_congruence h X) (by change Xᴴ*(1:Sq V)*X=1; simpa using hX) hc
  have hcomp (B : Sq (Fin 2)) : Xᴴ*lift X B*X=B := by
    calc
      _ = (Xᴴ*X)*B*(Xᴴ*X) := by simp only [lift,Matrix.mul_assoc]
      _ = _ := by rw [hX,Matrix.one_mul,Matrix.mul_one]
  apply raw_incompatible ht
  change compatible (fun i => Xᴴ*((t:ℂ) • lift X (raw i))*X) at hz
  change compatible (fun i => ((t:ℝ):ℂ) • raw i)
  simpa only [Matrix.mul_smul,Matrix.smul_mul,hcomp] using hz

theorem raw_binary (i : Fin 2) : binary (raw i) := by
  have h : (1+raw i).PosSemidef ∧ (1-raw i).PosSemidef := by
    fin_cases i <;> first | exact symmetry_bounds _ pauli_laws.1 pauli_laws.2.2.1
                          | exact symmetry_bounds _ pauli_laws.2.1 pauli_laws.2.2.2.1
  exact ⟨(positive_iff_psd _).2 h.1,(positive_iff_psd _).2 h.2⟩

theorem bank_binary (X : Matrix V (Fin 2) ℂ) (hx : Xᴴ*X=1) (i : Fin 2) : binary (bank X i) := by
  let P := X*Xᴴ
  have hPP : P*P=P := by
    calc
      _ = X*(Xᴴ*X)*Xᴴ := by simp only [P,Matrix.mul_assoc]
      _ = _ := by rw [hx,Matrix.mul_one]
  have hm : (1-P).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self ((1:Sq V)-P)
    have hp : P.IsHermitian := isHermitian_mul_conjTranspose_self X
    simpa only [conjTranspose_sub,conjTranspose_one,hp.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hPP,sub_self,sub_zero] using h
  have a := hm.add (((positive_iff_psd _).1 (raw_binary i).1).mul_mul_conjTranspose_same X)
  have b := hm.add (((positive_iff_psd _).1 (raw_binary i).2).mul_mul_conjTranspose_same X)
  constructor <;> apply (positive_iff_psd _).2
  · convert a using 1
    simp only [P,bank,lift,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one]
    abel
  · convert b using 1
    simp only [P,bank,lift,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
    abel

theorem binary_scaled (M : Sq V) (hb : binary M) {t:ℝ} (ht : 0≤t) (h1 : t≤1) :
    binary ((t:ℂ) • M) := by
  have hbase : (((1-t) • (1:Sq V))).PosSemidef := PosSemidef.one.smul (sub_nonneg.mpr h1)
  have hp := hbase.add (((positive_iff_psd _).mp hb.1).smul ht)
  have hm := hbase.add (((positive_iff_psd _).mp hb.2).smul ht)
  constructor <;> apply (positive_iff_psd _).mpr
  · convert hp using 1
    change 1+t • M=(1-t) • (1:Sq V)+t • (1+M)
    module
  · convert hm using 1
    change 1-t • M=(1-t) • (1:Sq V)+t • (1-M)
    module

#print axioms bank_incompatible
#print axioms bank_binary
#print axioms binary_scaled
end QuantumPublicationTargets.PauliBank
