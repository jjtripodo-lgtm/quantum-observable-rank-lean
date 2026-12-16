import MeasurementMinimumSettings
/-! Single exact endpoint of a regular radial path, allowing an infinite
endpoint for a degenerate bank. Both responses always use the original
bank's physically valid window, not a recomputed pullback window. -/
open scoped BigOperators Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.L2Operator
open Matrix Set
namespace QuantumPublicationTargets.ThresholdSemantics
open ConeSeparation BoundaryDual Transport PauliBank AssistedUpper
variable {V U E A:Type*} [Fintype V] [Fintype U] [Fintype E] [Fintype A]
variable [DecidableEq V] [DecidableEq U] [DecidableEq A] {k:ℕ}
noncomputable local instance instMatrixCStar : CStarAlgebra (Sq V) where
theorem comp_zero : compatible (0:Fin k→Sq V) := by
  classical
  let H (b:Bool) (s:Fin k→Bool) : Sq V := if s=(fun _=>b) then 1 else 0
  have hh (b:Bool) : ∀ s,positive (H b s) := by
    intro s;unfold H;split
    · exact (positive_iff_psd _).2 PosSemidef.one
    · exact positive_zero
  have hm (b:Bool) : ∑s,H b s=1 := by simp [H]
  have hv (b:Bool) (i:Fin k) : (∑s, if s i then H b s else -H b s)=(if b then 1 else -1) := by
    rw [Finset.sum_eq_single (fun _=>b)]
    · simp [H]
    · intro s _ hs;simp [H,hs]
    · simp
  have hp (b:Bool) : (1,fun _:Fin k=> if b then 1 else -(1:Sq V))∈cone k V := by
    exact (mem_cone_iff _).2 ⟨H b, hh b,hm b,hv b⟩
  have q:=cone_convex (hp true) (hp false) (by norm_num:0≤(1/2:ℝ)) (by norm_num:0≤(1/2:ℝ)) (by norm_num)
  apply (mem_cone_iff _).1
  convert q using 1
  apply Prod.ext
  · change 1=(1/2:ℝ) • (1:Sq V)+(1/2:ℝ) • 1
    module
  · funext i
    change (0:Sq V)=(1/2:ℝ) • 1+(1/2:ℝ) • (-1)
    module

theorem comp_scaled (B:Fin k→Sq V) (hc:compatible B) {r:ℝ} (hr:0≤r) (h1:r≤1) :
    compatible (radial B r) := by
  have h:=cone_convex ((mem_cone_iff B).2 hc) ((mem_cone_iff _).2 (@comp_zero V _ _ k)) hr (sub_nonneg.mpr h1)
    (show r+(1-r)=1 by ring)
  apply (mem_cone_iff _).1
  convert h using 1
  apply Prod.ext
  · change 1=r • (1:Sq V)+(1-r) • 1;module
  · funext i;change (r:ℂ) • B i=r • B i+(1-r) • 0;simp

theorem comp_closed : IsClosed {B:Fin k→Sq V|compatible B} := by
  simp_rw [← mem_cone_iff]
  exact cone_closed.preimage (continuous_const.prodMk continuous_id)
theorem binary_closed : IsClosed {A:Sq V|binary A} := by
  simp only [binary,positive_iff_psd,Set.setOf_and]
  exact (closed_psd.preimage (continuous_const.add continuous_id)).inter (closed_psd.preimage (continuous_const.sub continuous_id))

def window (B:Fin k→Sq V) (C:Fin k→Sq U) : Set ℝ :=
  {r | 0≤r ∧ (∀ i,binary (radial B r i)) ∧ compatible (radial C r)}

theorem window_closed (B:Fin k→Sq V) (C:Fin k→Sq U) : IsClosed (window B C) := by
  simp only [window,Set.setOf_and,Set.setOf_forall]
  refine isClosed_Ici.inter ((isClosed_iInter fun i=>binary_closed.preimage ?_).inter (comp_closed.preimage ?_))
  · change Continuous (fun r:ℝ=>(r:ℂ) • B i);fun_prop
  · apply continuous_pi
    intro i
    change Continuous (fun r:ℝ=>(r:ℂ) • C i);fun_prop

theorem window_zero (B:Fin k→Sq V) (C:Fin k→Sq U) : 0∈window B C := by
  refine ⟨le_rfl,fun i=>?_,?_⟩
  · simp only [radial,Complex.ofReal_zero,zero_smul,binary,add_zero,sub_zero,and_self]
    exact (positive_iff_psd _).2 PosSemidef.one
  · change compatible (fun i=>(↑(0:ℝ):ℂ) • C i)
    simpa only [Complex.ofReal_zero,zero_smul,Pi.zero_def] using (@comp_zero U _ _ k)

theorem window_down (B:Fin k→Sq V) (C:Fin k→Sq U) {r s:ℝ} (hr:0≤r) (hrs:r≤s) (hs:s∈window B C) :
    r∈window B C := by
  by_cases hz:s=0
  · have e:r=0:=by linarith
    rw [e];exact window_zero B C
  have pos:=lt_of_le_of_ne hs.1 (Ne.symm hz)
  have lo:=div_nonneg hr pos.le
  have hi: r/s≤1 := (div_le_one pos).2 hrs
  have scB : radial (radial B s) (r/s)=radial B r := by
    funext i; simp only [radial,smul_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ hz]
  have scC : radial (radial C s) (r/s)=radial C r := by
    funext i; simp only [radial,smul_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ hz]
  exact ⟨hr,fun i=>scB ▸ binary_scaled _ (hs.2.1 i) lo hi,scC ▸ comp_scaled _ hs.2.2 lo hi⟩

noncomputable def endpoint (S:Set ℝ) : WithTop ℝ := by
  classical
  exact if BddAbove S then ↑(sSup S) else ⊤

theorem mem_window_iff (B:Fin k→Sq V) (C:Fin k→Sq U) (r:ℝ) :
    r∈window B C ↔ 0≤r ∧ (r:WithTop ℝ)≤endpoint (window B C) := by
  classical
  let S:=window B C
  have nz:S.Nonempty:=⟨0,window_zero B C⟩
  change r∈S ↔ 0≤r ∧ (r:WithTop ℝ)≤endpoint S
  by_cases hb:BddAbove S
  · simp only [endpoint,if_pos hb,WithTop.coe_le_coe]
    exact ⟨fun h=>⟨h.1,le_csSup hb h⟩,fun h=>window_down B C h.1 h.2 ((window_closed B C).csSup_mem nz hb)⟩
  · simp only [endpoint,if_neg hb,le_top,and_true]
    refine ⟨fun h=>h.1,fun h=>?_⟩
    obtain ⟨s,hs,hrs⟩:=not_bddAbove_iff.mp hb r
    exact window_down B C h hrs.le hs

theorem radial_iff_endpoint (K:E→Matrix V U ℂ) (B:Fin k→Sq (V×A)) :
    radialPreserved K B ↔ endpoint (window B B)=endpoint (window B (fun i=>pullback (ancillaKraus K) (B i))) := by
  classical
  let J:=ancillaKraus (A:=A) K
  let C:=fun i=>pullback J (B i)
  have pe (r:ℝ) : (fun i=>pullback J (radial B r i))=radial C r :=
    funext fun i=>pullback_smul J r (B i)
  constructor
  · intro h
    apply congrArg endpoint
    ext r
    change (0≤r ∧ (∀i,binary (radial B r i)) ∧ compatible (radial B r)) ↔
      (0≤r ∧ (∀i,binary (radial B r i)) ∧ compatible (radial C r))
    refine and_congr_right (fun hr=>and_congr_right fun hv=>?_ )
    simpa only [← pe] using h r hr hv
  · intro eq r hr hb
    change compatible (radial B r) ↔ compatible (fun i=>pullback J (radial B r i))
    rw [pe]
    have h : r∈window B B ↔ r∈window B C := by
      rw [mem_window_iff,mem_window_iff,eq]
    simpa only [window,Set.mem_setOf_eq,hr,hb,implies_true,true_and] using h

#print axioms window_closed
#print axioms mem_window_iff
#print axioms radial_iff_endpoint
end QuantumPublicationTargets.ThresholdSemantics
