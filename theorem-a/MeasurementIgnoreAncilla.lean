import MeasurementWhitenedBank
/-! An unused ancillary wire preserves the output-only compatibility query
in both directions, with actual Kraus pullback, even on degenerate paths. -/
open scoped Matrix BigOperators Kronecker MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.IgnoreAncilla
open Transport ConeSeparation WhitenedBank ExposedRadial
variable {V U E A : Type*} [Fintype V] [Fintype U] [Fintype E] [Fintype A]
variable [DecidableEq V] [DecidableEq U] [DecidableEq A]

omit [DecidableEq V] in
theorem amp_positive {P : Sq V} (hp : positive P) : positive (P ⊗ₖ (1:Sq A)) :=
  (positive_iff_psd _).mpr (((positive_iff_psd _).mp hp).kronecker (PosSemidef.one (n:=A)))

theorem amp_binary {P : Sq V} (hp : binary P) : binary (P ⊗ₖ (1:Sq A)) := by
  constructor
  · simpa only [add_kronecker,one_kronecker_one] using (amp_positive (A:=A) hp.1)
  · have e : ((1-P) ⊗ₖ (1:Sq A)) = 1-P ⊗ₖ (1:Sq A) := by
      change ampHom (T:=A) (1-P)=_
      rw [map_sub]
      exact congrArg (fun x=>x-P⊗ₖ(1:Sq A)) one_kronecker_one
    exact e ▸ amp_positive (A:=A) hp.2

omit [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem amp_pull (K : E→Matrix V U ℂ) (P : Sq V) :
    pullback (ancillaKraus (A:=A) K) (P⊗ₖ (1:Sq A)) = pullback K P ⊗ₖ (1:Sq A) := by
  simp only [pullback_matrix,ancilla_eq,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  exact (map_sum (ampHom (T:=A)) ..).symm

theorem amp_compatible_iff [Nonempty A] {k:ℕ} (M : Fin k→Sq V) :
    compatible (fun i => M i ⊗ₖ (1:Sq A)) ↔ compatible M := by
  classical
  refine ⟨?_, compatible_of_positive_unital (ampHom (T:=A)) (fun _ h => amp_positive h) one_kronecker_one⟩
  intro hc
  let a0 : A := Classical.arbitrary A
  let Y : Matrix (V×A) V ℂ := fun p i => if p=(i,a0) then 1 else 0
  have cy (B : Sq V) : Yᴴ*(B⊗ₖ (1:Sq A))*Y=B := by
    ext i j
    simp [Y,Matrix.mul_apply,ite_mul,conjTranspose_apply,apply_ite,Matrix.kroneckerMap_apply]
  have yy : Yᴴ*(1:Sq (V×A))*Y=1 := by simpa only [one_kronecker_one] using cy 1
  have hh := compatible_of_positive_unital (compressHom Y) (fun P h => positive_congruence h Y) yy hc
  change compatible (fun i => Yᴴ*(M i⊗ₖ (1:Sq A))*Y) at hh
  simpa only [cy] using hh

theorem geometry_bank {d a k:ℕ} (hd : 0<d) (ha : 0<a) (g : Geometry k (Fin d)) :
    bankExists d a k := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  obtain ⟨M,hbin,det⟩ := common_unassisted_bank g
  let bank (i : Fin k) := M i⊗ₖ(1:Sq (Fin a))
  refine ⟨bank,fun i => amp_binary (hbin i), fun D e K _ _ hu => ⟨?_,fun hc => fullCode_radialPreserved K hu hc _⟩⟩
  intro hp
  apply (det D e K hu).mp
  intro t ht bt
  have s (i) : radial bank t i = radial M t i ⊗ₖ (1:Sq (Fin a)) := by
    simp only [bank,radial,smul_kronecker]
  have h := hp t ht (fun i => s i ▸ amp_binary (bt i))
  simp only [s,amp_pull,amp_compatible_iff] at h
  have eq : radial bank t = fun i=>radial M t i ⊗ₖ (1:Sq (Fin a)) := funext s
  rwa [eq,amp_compatible_iff] at h
#print axioms amp_compatible_iff
#print axioms geometry_bank
end QuantumPublicationTargets.IgnoreAncilla
