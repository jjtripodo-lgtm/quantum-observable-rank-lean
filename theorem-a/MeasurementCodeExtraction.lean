import MeasurementLogicalQubit
import MeasurementMissingChannel
/-! A two-plane whose system Schmidt components span the whole output
converts simultaneous scalar intertwiners into an isometric physical code. -/
open scoped Matrix BigOperators
open Matrix
namespace QuantumPublicationTargets.CodeExtraction
open Transport MissingChannel TraceDual PhysicalSquares KrausRigidity LogicalQubit
variable {V U E A T : Type*} [Fintype U] [Fintype V] [Fintype E] [Fintype A] [Fintype T]

def slices (X : Matrix (V × A) T ℂ) : Matrix V (A × T) ℂ :=
  fun j ai => X (j,ai.1) ai.2

def fullSchmidt (X : Matrix (V × A) T ℂ) [DecidableEq V] : Prop :=
    ∃ B : Matrix (A × T) V ℂ, slices X * B = 1

omit [Fintype V] [Fintype E] [Fintype T] in
theorem slice_mul [DecidableEq A] (K : E→Matrix V U ℂ) (e:E)
    (Y : Matrix (U × A) T ℂ) :
    slices (ancillaKraus K e * Y) = K e * slices Y := by
  ext i q
  simp [Matrix.mul_apply,slices,Fintype.sum_prod_type,ancillaKraus,ite_mul]

theorem normalize_code [DecidableEq U] [DecidableEq V] (K : E→Matrix V U ℂ)
    (hu : unitalKraus K) (L : Matrix U V ℂ) (c : E→ℂ) (hn : c≠0)
    (hc : ∀ e, K e*L=c e • (1 : Sq V)) : fullCode K := by
  classical
  let eu : EuclideanSpace ℂ E := WithLp.toLp 2 c
  have hene : eu ≠ 0 := fun he => hn (congrArg WithLp.ofLp he)
  let z : ℂ := (‖eu‖ : ℂ)⁻¹
  let cu := z • eu
  have hnorm : ‖cu‖=1 := norm_smul_inv_norm hene
  have hsc : ∑ v, star (cu v) * cu v = 1 := by
    have hi := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ cu
    rw [hnorm,EuclideanSpace.inner_eq_star_dotProduct] at hi
    calc
      _ = ∑ v, cu v*star (cu v) := Finset.sum_congr rfl (fun v _ => mul_comm ..)
      _ = 1 := by simpa [dotProduct] using hi
  have hM (e : E) : K e*(z • L)=cu e • (1:Sq V) := by
    change _ = (z*c e) • (1:Sq V)
    rw [Matrix.mul_smul,hc,smul_smul]
  have hrec := partial_recovery K (1:Sq V) (z • L) (fun e => cu e) hsc hM 1
  change pullback K 1 = 1 at hu
  apply (fullCode_matrix K).mpr
  exact ⟨z • L,fun e => cu e,by simpa only [hu,Matrix.mul_one,Matrix.conjTranspose_one] using hrec,hM⟩

theorem code_from_schmidt [DecidableEq U] [DecidableEq V] [DecidableEq A]
    (K : E→Matrix V U ℂ) (hu : unitalKraus K) (X : Matrix (V×A) T ℂ)
    (hX : fullSchmidt X) (Y : Matrix (U×A) T ℂ) (c : E→ℂ) (hn : c≠0)
    (h : ∀ e, ancillaKraus K e*Y=c e • X) : fullCode K := by
  obtain ⟨B,hb⟩ := hX
  apply normalize_code K hu (slices Y*B) c hn
  intro e
  rw [← Matrix.mul_assoc,← slice_mul,h]
  have he : slices (c e • X) = c e • slices X := rfl
  rw [he,Matrix.smul_mul,hb]

/-- A literal amplified channel, two logical basis vectors, and one
joint Tsirelson saturation imply a genuine full code of the base channel.
This includes the shared environment and removes an ancilla by taking all
Schmidt slices together, not by choosing separate codes for each output. -/
theorem joint_score_implies_fullCode [DecidableEq U] [DecidableEq V] [DecidableEq A]
    (K : E→Matrix V U ℂ) (hu : unitalKraus K) (X : Matrix (V×A) (Fin 2) ℂ)
    (hX : Xᴴ*X=1) (hfull : fullSchmidt X) (W S T : Sq (U×A)) (hwne : W≠0)
    (hS : S.IsHermitian) (hs2 : S*S=1) (hT : T.IsHermitian) (ht2 : T*T=1)
    (w : ℝ) (hw : w^2=1/2)
    (score : 2*hs W+w*(pairing (S+T) (Wᴴ*pullback (ancillaKraus K) (lift X sx)*W) +
        pairing (S-T) (Wᴴ*pullback (ancillaKraus K) (lift X sz)*W)) ≤ 0) :
    fullCode K := by
  classical
  let J := ancillaKraus (A:=A) K
  have hJ : unitalKraus J := unital_ancilla K hu
  let P := X*Xᴴ
  let L := lift X sx
  let M := lift X sz
  have hp : P.IsHermitian := isHermitian_mul_conjTranspose_self X
  have p2 : P*P=P := by
    calc
      _ = X*(Xᴴ*X)*Xᴴ := by simp only [P,Matrix.mul_assoc]
      _ = _ := by rw [hX,Matrix.mul_one]
  have hl := lift_herm X pauli_laws.1
  have hm := lift_herm X pauli_laws.2.1
  have l2 : L*L=P := by rw [show L*L=lift X (sx*sx) from lift_mul X hX _ _,pauli_laws.2.2.1];simp [lift,P]
  have m2 : M*M=P := by rw [show M*M=lift X (sz*sz) from lift_mul X hX _ _,pauli_laws.2.2.2.1];simp [lift,P]
  have allE := endpoint_slices J hJ W hp p2 hl l2 hm m2 hS hs2 hT ht2 w hw score
  let R e := J e*W
  obtain ⟨f,hf⟩ : ∃ f, R f≠0 := by
    by_contra! hn
    apply hwne
    apply (hs_zero W).mp
    rw [←total_hs J hJ W]
    change ∑ e, hs (R e)=0
    simp [hn,hs]
  have ha : ((-w) • (S+T)).IsHermitian := (hS.add hT).smul (show IsSelfAdjoint (-w) from rfl)
  have hb : ((-w) • (S-T)).IsHermitian := (hS.sub hT).smul (show IsSelfAdjoint (-w) from rfl)
  choose c hcf using fun e => commutant_from_intertwiners X hX (R e) (R f) _ _ ha hb
    (allE e).1 (allE e).2.1 (allE f).2.1 (allE e).2.2 (allE f).2.2
  have hcn : c≠0 := by
    intro he
    exact (nonzero_scalar X (R f) hf (allE f).1 (hcf f)) (congrFun he f)
  apply code_from_schmidt K hu X hfull (W*(R f)ᴴ*X) c hcn
  intro e
  simpa only [R,J,Matrix.mul_assoc] using hcf e

#print axioms normalize_code
#print axioms code_from_schmidt
#print axioms joint_score_implies_fullCode
end QuantumPublicationTargets.CodeExtraction
