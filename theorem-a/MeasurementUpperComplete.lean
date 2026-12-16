import MeasurementChainExposure
import MeasurementChainMargins
/-! The two/three-setting physical upper theorem for every system and every
positive ancillary dimension. The unassisted three-setting bank is an
explicit alternating real Jacobi construction inside the full complex model.
It is an existence proof for the same resource bound, not a claim of the
quantitative margins of a different bank. -/
open scoped Matrix BigOperators MatrixOrder ComplexOrder
open Matrix
namespace QuantumPublicationTargets.UpperComplete
open ChainAxis ChainLink ChainExposure ChainIrreducible ChainMargins TripleSigns
open ExposedSystem ExposedCriterion WhitenedBank SectorGeometry SupportComplement

noncomputable def chainGeometry (d:ℕ) (hd:2≤d) : Geometry 3 (Fin d) := by
  let y:=Y d
  let z:=Z d
  let w:=W d
  let p:=frame y z (plusP d) (minusP d) (xP d)
  have ⟨yh,zh,yu,zu⟩:=axes d
  have wh:=wHerm hd
  have ⟨yp,yn⟩:=symmPSD _ yh yu
  have ⟨zp,zn⟩:=symmPSD _ zh zu
  have ⟨wp,wn⟩:=wPSD hd
  have ⟨xp,xn⟩:=xPSD hd
  have ⟨hp,hm,he⟩:=parentPSD hd
  have ps (s:Fin 3→Bool) : (p s).PosSemidef := by
    rw [enumerate s]
    generalize s 0=a; generalize s 1=b; generalize s 2=c
    cases a <;> cases b <;> cases c <;> first | exact he | exact yp | exact zp | exact hp | exact hm | exact zn | exact yn | exact PosSemidef.zero
  have sector:=signed_sector_pd (by decide:0<3) p ps (sectors hd)
  refine ⟨p,prices y z w,ps,sector.1,?_,?_,?_,row_rank _ _ _ _ _ w_rows,price_scalar hd,sector.2⟩
  · intro i
    fin_cases i
    · exact (yh.add zh).smul (k:=(1/2:ℝ)) (by simp [IsSelfAdjoint])
    · exact (yh.add wh).smul (k:=(1/2:ℝ)) (by simp [IsSelfAdjoint])
    · exact (zh.add wh).smul (k:=(1/2:ℝ)) (by simp [IsSelfAdjoint])
  · intro s
    rw [enumerate s,price_eval]
    generalize s 0=a; generalize s 1=b; generalize s 2=c
    cases a <;> cases b <;> cases c <;> simp only [switch,← sub_eq_add_neg] <;>
      first | exact xn | exact yn | exact zn | exact wp | exact wn | exact zp | exact yp | exact xp
  · intro s
    rw [enumerate s,price_eval]
    generalize s 0=a; generalize s 1=b; generalize s 2=c
    have ⟨eyp,eyn⟩:=symmetry_expose _ yu
    have ⟨ezp,ezn⟩:=symmetry_expose _ zu
    have ⟨ewp,ewn⟩:=wp_expose hd
    have ex:=xp_expose hd
    cases a <;> cases b <;> cases c
    · change xP d*(-X d)= -xP d;rw [Matrix.mul_neg,ex]
    · exact eyn
    · exact ezn
    · exact ewp
    · change minusP d*(-W d)= -minusP d;rw [Matrix.mul_neg,ewn]
    · exact ezp
    · exact eyp
    · change 0*_= -(0:Sq _);simp
/-- Explicit uniform three-setting test in every complex dimension d≥2,
unassisted or with any trusted ancilla of positive dimension. -/
theorem unassisted_three_upper (d a:ℕ) (hd:2≤d) (ha:1≤a) : bankExists d a 3 :=
  IgnoreAncilla.geometry_bank (by omega) ha (chainGeometry d hd)

/-- Original full physical target. This is an exact-radial-oracle statement. -/
theorem physical_upper_unconditional : upperTarget := by
  intro d a hd ha
  split_ifs with h
  · exact AssistedUpper.assisted_pair_upper d a hd h
  · exact unassisted_three_upper d a hd ha

#print axioms chainGeometry
#print axioms unassisted_three_upper
#print axioms physical_upper_unconditional
end QuantumPublicationTargets.UpperComplete
