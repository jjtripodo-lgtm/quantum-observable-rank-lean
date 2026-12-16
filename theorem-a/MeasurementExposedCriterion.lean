import MeasurementExposedSystem
import MeasurementAssistedUpper
/-! General reusable physical criterion: a finite output-side exposed sign
frame with injective row incidence and scalar commutant detects full codes.
The proof uses neither the inverse nor the inverse square root of the
possibly singular input supporting dual. -/
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology
open Matrix Set Filter
namespace QuantumPublicationTargets.ExposedCriterion
open BoundaryDual SupportComplement ExposedSystem CodeExtraction MatrixSeparator Transport
open TraceDual ConeSeparation AssistedUpper
variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V] {k:ℕ}

def parentBank (G : (Fin k→Bool)→Sq V) : Fin k→Sq V :=
  fun i => ∑ s,signed (s i) (G s)

theorem physical_kernel (K : E→Matrix V U ℂ) (hu : unitalKraus K)
    (Q : Sq V) (hi : IsUnit Q.det)
    (P : (Fin k→Bool)→Sq V) (C : Fin k→Sq V)
    (hc : ∀ i,(C i).IsHermitian) (he : ∀ s, P s*signSum s C= -P s)
    (hsep : separatingRows P) (hcom : scalarCommutant C)
    (H : Price k U) (hf : feasible H) (hn : H≠0)
    (kill : ∀ s e,(Q*P s*Q)*K e*signPrice H s=0) : fullCode K := by
  let R e := Q*K e
  have he' (e s) : P s*R e*signPrice H s=0 := by
    have hh := congrArg (fun B : Matrix V U ℂ => Q⁻¹*B) (kill s e)
    calc
      _ = Q⁻¹*((Q*P s*Q)*K e*signPrice H s) := by
        have h := Q.nonsing_inv_mul hi
        calc
          _ = (Q⁻¹*Q)*(P s*R e*signPrice H s) := by rw [h,Matrix.one_mul]
          _ = _ := by simp only [R,Matrix.mul_assoc]
      _ = _ := by simpa only [Matrix.mul_zero] using hh
  have eq (e) := intertwiners C P he hsep (R e) H (he' e)
  apply code_of_scalar_cross K hu Q hi H.1 (mass_psd H hf) (mass_ne_zero H hf hn)
  exact fun e f => hcom _ (weighted_cross C hc H hf (R e) (R f) (eq e) (eq f))

/-- A claimed triple is used only via explicit output-side frame facts
and physical radial validity; neither a code nor its converse is assumed. -/
theorem detection_of_exposed (K : E→Matrix V U ℂ) (hu : unitalKraus K)
    (Q : Sq V) (hi : IsUnit Q.det)
    (P : (Fin k→Bool)→Sq V) (C : Fin k→Sq V)
    (hc : ∀ i,(C i).IsHermitian) (he : ∀ s, P s*signSum s C= -P s)
    (hsep : separatingRows P) (hcom : scalarCommutant C)
    (G : (Fin k→Bool)→Sq V) (hG : ∀ s,G s=Q*P s*Q)
    (hg : ∀ s,(G s).PosSemidef) (hs : ∑ s,G s=1)
    (B : ℕ→Fin k→Sq U) (hb : ∀ n i, (B n i).IsHermitian) (hn : ∀ n,¬compatible (B n))
    (lim : Tendsto B atTop (𝓝 (fun i => pullback K (parentBank G i)))) : fullCode K := by
  have cm : compatible (parentBank G) := ⟨G,fun s => (positive_iff_psd _).mpr (hg s),hs,fun _ => rfl⟩
  obtain ⟨H,hne,hf,hz⟩ := supporting_price _ (compatible_pullback K hu cm) hb hn lim
  apply physical_kernel K hu Q hi P C hc he hsep hcom H hf hne
  intro s e
  rw [← hG s]
  exact physical_zero_slacks K hu G hg hs H hf hz s e

#print axioms physical_kernel
#print axioms detection_of_exposed
end QuantumPublicationTargets.ExposedCriterion
