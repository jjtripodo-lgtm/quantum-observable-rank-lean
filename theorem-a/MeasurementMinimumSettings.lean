import MeasurementUpperComplete
import MeasurementPairLowerComplete
/-! Exact minimum arity for the full radial compatibility-information model.
Not a claim about finite exact Boolean membership experiments. -/
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.MinimumSettings
open Transport ConeSeparation PairLowerComplete AssistedUpper UpperComplete
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem singleton_compatible (B:Fin 1→Sq V) (hb:∀i,binary (B i)) : compatible B := by
  classical
  let P : Bool→Sq V := fun b => (1/2:ℝ) • (if b then 1+B 0 else 1-B 0)
  let G (s:Fin 1→Bool) := P (s 0)
  have two (f:(Fin 1→Bool)→Sq V) :
      (∑s,f s)=f (fun _ => true)+f (fun _ => false) := by
    let e:Bool ≃ (Fin 1→Bool) := ⟨fun b _=>b,fun s=>s 0,fun _=>rfl,fun s=>by funext i;exact congrArg s (Subsingleton.elim _ _)⟩
    rw [← Equiv.sum_comp e f,Fintype.sum_bool]
    rfl
  refine ⟨G,fun s => ?_,?_,?_⟩
  · apply (positive_iff_psd _).2
    apply Matrix.PosSemidef.smul _ (by norm_num: (0:ℝ)≤1/2)
    cases s 0 <;> first | exact (positive_iff_psd _).1 (hb 0).1 | exact (positive_iff_psd _).1 (hb 0).2
  · rw [two G];dsimp [G,P];module
  · intro i
    have hi : i=0:=Subsingleton.elim _ _
    rw [hi,two (fun s=>if s 0 then G s else -G s)];dsimp [G,P]; module

theorem small_compatible {k:ℕ} (hk:k≤1) (B:Fin k→Sq V) (hb:∀i,binary (B i)) : compatible B := by
  rcases (show k=0∨k=1 by omega) with rfl|rfl
  · exact ⟨fun _=>1,fun _ => (positive_iff_psd _).2 PosSemidef.one,by simp,fun i=>Fin.elim0 i⟩
  · exact singleton_compatible B hb

theorem no_small_bank {d a k:ℕ} (hd:2≤d) (hk:k≤1) : ¬bankExists d a k := by
  classical
  let r:Fin d := ⟨0,by omega⟩
  let K:Fin 1→Matrix (Fin d) (Fin 1) ℂ := fun _ i _=>if i=r then 1 else 0
  have hu:unitalKraus K := by
    unfold unitalKraus
    rw [pullback_matrix]
    ext i j
    simp [K,Matrix.mul_apply,Matrix.one_apply,Subsingleton.elim i j]
  have hn:¬fullCode K := by
    rintro hh
    obtain ⟨J,c,hJ,hK⟩ := (fullCode_matrix K).1 hh
    have e:= (rank_mul_le_right Jᴴ J).trans (rank_le_card_height J)
    rw [hJ,Matrix.rank_one,Fintype.card_fin,Fintype.card_fin] at e; omega
  rintro ⟨B,_,detect⟩
  apply hn ((detect 1 1 K (by decide) (by decide) hu).mp ?_)
  intro t ht hb
  have hc:=small_compatible hk _ hb
  exact ⟨fun _=>compatible_pullback _ (unital_ancilla K hu) hc,fun _=>hc⟩

theorem no_pair_bank {d a:ℕ} (ha:1≤a) (h:2*a<d) : ¬bankExists d a 2 := by
  rintro ⟨B,_,detect⟩
  obtain ⟨D,e,f,K,L,hD,hE,hF,hu,hv,hk,hl,match'⟩:=physical_pair_lower_unconditional d a ha h
  apply hk ((detect D e K hD hE hu).mp ?_)
  have pl:radialPreserved L B:=(detect D f L hD hF hv).mpr hl
  intro t ht hb
  exact (pl t ht hb).trans (match' _ hb).symm

/-- Sharp alternative: the exact least size of a binary bank deciding full
code by physical radial-oracle preservation is two iff d≤2a, else three. -/
theorem exact_minimum (d a:ℕ) (hd:2≤d) (ha:1≤a) :
    IsLeast {k:ℕ|bankExists d a k} (if d≤2*a then 2 else 3) := by
  refine ⟨physical_upper_unconditional d a hd ha,?_⟩
  intro k h
  change bankExists d a k at h
  split_ifs with q
  · by_contra! e
    exact no_small_bank hd (by omega) h
  · by_contra! e
    by_cases hk:k=2
    · subst k;exact no_pair_bank ha (by omega) h
    · exact no_small_bank hd (by omega) h

/-- Degenerate one-dimensional output: any nonempty input transmits
the unique state; even the empty bank suffices. -/
theorem unit_output_code (D e:ℕ) (hD:0<D) (K:Fin e→Matrix (Fin 1) (Fin D) ℂ) : fullCode K := by
  classical
  let u:Fin D:=⟨0,hD⟩
  let J:Matrix (Fin D) (Fin 1) ℂ := fun i _=>if i=u then 1 else 0
  refine (fullCode_matrix K).2 ⟨J,fun f=>K f 0 u,?_,?_⟩
  · ext i j
    simp [J,Matrix.mul_apply,conjTranspose_apply,apply_ite,Matrix.one_apply,Subsingleton.elim i j]
  · intro f
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    simp [J,Matrix.mul_apply,mul_ite,hi,hj]

theorem unit_output_minimum (a:ℕ) : IsLeast {k:ℕ | bankExists 1 a k} 0 := by
  constructor
  · refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun D e K hD he hu=>?_⟩
    have hc:=unit_output_code D e hD K
    exact ⟨fun _=>hc,fun _=>fullCode_radialPreserved K hu hc _⟩
  · intro k _;exact Nat.zero_le k

#print axioms unit_output_minimum
#print axioms singleton_compatible
#print axioms no_small_bank
#print axioms no_pair_bank
#print axioms exact_minimum
end QuantumPublicationTargets.MinimumSettings
