import MeasurementBellTest
import MeasurementJordanMatrices
/-! Complete manuscript lower comparison. The qubit-compression ingredient
is the previously established Wolf–Pérez-García–Fernández theorem; its
finite-dimensional proof is replayed here, not taken as a hypothesis. -/
open scoped Matrix BigOperators MatrixOrder ComplexOrder
open Matrix Module
namespace QuantumPublicationTargets.PairLowerComplete
open PairReduction TwoColumn Bell PairNormalization BlockFrames TraceDual

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Preserve precisely the trace budget across one common Jordan basis.
No commutation with the tested observable C or the witness W is assumed. -/
theorem split_price {ι : Type*} [Fintype ι] {q : ι → ℕ}
    (X : (i : ι) → Matrix U (Fin (q i)) ℂ)
    (sumX : ∑ i, X i*(X i)ᴴ=1) (B C : Sq U)
    (stable : ∀ i, B*X i = X i*((X i)ᴴ*B*X i)) :
    (∑ i, pairing ((X i)ᴴ*B*X i) ((X i)ᴴ*C*X i)) = pairing B C := by
  have e (i : ι) : X i*((X i)ᴴ*B*X i)*(X i)ᴴ = B*(X i*(X i)ᴴ) := by
    rw [← stable i,Matrix.mul_assoc]
  simp_rw [pairing_cycle,e]
  unfold pairing
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,sumX,Matrix.mul_one]

/-- Every incompatible finite binary pair has an incompatible single
isometric compression of dimension at most two (including biased effects). -/
theorem physical_pair_compression : PairCompression U := by
  classical
  intro A hb hbad
  obtain ⟨W,S,T,hW,hS,hs,hT,ht,hneg⟩ := same_space_symmetries A hb hbad
  obtain ⟨F,hf,hI⟩ := jordan_resolution S T hS hs hT ht
  let X (i : F) := frame i.val
  let B (i : F) := (X i)ᴴ*S*X i
  let D (i : F) := (X i)ᴴ*T*X i
  let V (i : F) := W*X i
  have ig (i : F) : (X i)ᴴ*X i=1 := frame_isometry i.val
  have sp := symmetry_bounds S hS hs
  have tp := symmetry_bounds T hT ht
  have con {K : Sq U} (hp : (1+K).PosSemidef) (hm : (1-K).PosSemidef) (i : F) :
      (1 + (X i)ᴴ*K*X i).PosSemidef ∧ (1 - (X i)ᴴ*K*X i).PosSemidef := by
    constructor
    · simpa only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,ig] using hp.conjTranspose_mul_mul_same (X i)
    · simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,ig] using hm.conjTranspose_mul_mul_same (X i)
  let test (i : F) := bellTest (B i) (D i) (con sp.1 sp.2 i).1 (con sp.1 sp.2 i).2
      (con tp.1 tp.2 i).1 (con tp.1 tp.2 i).2
  have spS := split_price X hI S (W*(A 0+A 1)*W) (fun i => (hf i.val i.property).2.1)
  have spT := split_price X hI T (W*(A 0-A 1)*W) (fun i => (hf i.val i.property).2.2)
  have spI := split_price X hI 1 (W*W) (fun i => by simp only [Matrix.one_mul,Matrix.mul_one,ig])
  have e (i : F) : score (test i) (V i) A = 2*pairing ((X i)ᴴ*(1:Sq U)*X i) ((X i)ᴴ*(W*W)*X i) +
      pairing ((X i)ᴴ*S*X i) ((X i)ᴴ*(W*(A 0+A 1)*W)*X i) +
      pairing ((X i)ᴴ*T*X i) ((X i)ᴴ*(W*(A 0-A 1)*W)*X i) := by
    change score (bellTest _ _ _ _ _ _) _ _ = _
    rw [score_bell]
    simp only [V,B,D,pairing,Matrix.conjTranspose_mul,hW.eq,Matrix.mul_one,ig,Matrix.one_mul,Matrix.mul_assoc]
  have sumneg : (∑ i : F, score (test i) (V i) A) < 0 := by
    simp_rw [e]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,spI,spS,spT]
    simpa only [pairing,Matrix.one_mul] using hneg
  have hex : ∃ i : F, score (test i) (V i) A < 0 := by
    by_contra! hx
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => hx i)) sumneg
  obtain ⟨i,hi⟩ := hex
  obtain ⟨j,Z,hj,hZ,hn⟩ := factor_negative (test i) (V i) A hi
  exact ⟨j,Z,hj.trans (hf i.val i.property).1,hZ,hn⟩

/-- The literal full physical lower theorem from JRL #17227: for every
trusted ancilla of dimension a≥1, if 2a<d, one fixed finite-dimensional
no-code channel and a full-code channel on exactly the same input and output
sizes agree on the compatibility of EVERY binary pair on output⊗ancilla. -/
theorem physical_pair_lower_unconditional : pairLowerTarget :=
  pairLowerTarget_of_compression fun _ _ _ _ => physical_pair_compression
#print axioms split_price
#print axioms physical_pair_compression
#print axioms physical_pair_lower_unconditional
end QuantumPublicationTargets.PairLowerComplete
