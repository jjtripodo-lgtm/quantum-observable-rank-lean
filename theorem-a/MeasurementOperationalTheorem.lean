import MeasurementDensityChannel
import MeasurementThresholdSemantics
/-! Paper theorem in literal input/output language, not merely the
coordinate full-code interface: a density matrix is a PSD trace-one matrix,
and the experiment reports one extended-real supremum of a compatibility
interval with the same original binary validity constraint. -/
open scoped Matrix BigOperators
namespace QuantumPublicationTargets.OperationalTheorem
open DensityChannel ThresholdSemantics MinimumSettings

def detectsByEndpoint (d a k:ℕ) : Prop :=
  ∃ B:Fin k → Sq (Fin d × Fin a),
    (∀i,binary (B i)) ∧ ∀(D e:ℕ) (K:Fin e → Matrix (Fin d) (Fin D) ℂ),
      0<D → 0<e → unitalKraus K →
        (endpoint (window B B)=endpoint (window B (fun i=>pullback (ancillaKraus K) (B i))) ↔
          transmitsStates K)

theorem endpoint_agrees (d a k:ℕ) (hd:0<d) : detectsByEndpoint d a k ↔ bankExists d a k := by
  letI : NeZero d:=⟨hd.ne'⟩
  constructor
  · rintro ⟨B,hb,h⟩
    refine ⟨B,hb,fun D e K hD he hu=>?_⟩
    exact (radial_iff_endpoint K B).trans ((h D e K hD he hu).trans (fullCode_iff_transmitsStates K hu).symm)
  · rintro ⟨B,hb,h⟩
    refine ⟨B,hb,fun D e K hD he hu=>?_⟩
    exact (radial_iff_endpoint K B).symm.trans ((h D e K hD he hu).trans (fullCode_iff_transmitsStates K hu))

/-- Theorem A with *literal* trace-one states and single exact endpoints.
The reported number is not a measurement-shot count, and is not a number
of Boolean queries. -/
theorem exact_physical_arity_and_states (d a:ℕ) (hd:0<d) (ha:0<a) :
    IsLeast {k:ℕ | detectsByEndpoint d a k}
      (if d=1 then 0 else if d≤2*a then 2 else 3) := by
  have e : {k:ℕ | detectsByEndpoint d a k}={k:ℕ|bankExists d a k} := by
    ext k;exact endpoint_agrees d a k hd
  rw [e]
  split_ifs with h q
  · subst d;exact unit_output_minimum a
  · simpa only [if_pos q] using exact_minimum d a (by omega) ha
  · simpa only [if_neg q] using exact_minimum d a (by omega) ha

#print axioms endpoint_agrees
#print axioms exact_physical_arity_and_states
end QuantumPublicationTargets.OperationalTheorem
