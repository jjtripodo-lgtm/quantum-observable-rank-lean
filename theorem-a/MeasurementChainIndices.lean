import MeasurementMatchingMatrices
/-! Exact matchings on a path, including the odd closing link. -/
namespace QuantumPublicationTargets.ChainIndices
set_option linter.unusedVariables false
variable {d : ℕ}
def lone (i : Fin d) : Prop := i.val+1=d ∧ d%2=1
instance (i : Fin d) : Decidable (lone i) := by unfold lone; infer_instance

def pair (i : Fin d) : Fin d :=
 if h : i.val%2=0 then
    if he : i.val+1<d then ⟨i.val+1,he⟩ else i
 else ⟨i.val-1,by omega⟩

def link (i : Fin d) : Fin d :=
 if h : i.val=0 then (if d%2=1 then ⟨d-1,by omega⟩ else i)
 else if lone i then ⟨0,by omega⟩
 else if i.val%2=0 then ⟨i.val-1,by omega⟩
 else if he : i.val+1 < d-d%2 then ⟨i.val+1,by omega⟩ else i

theorem pair_inv : Function.Involutive (pair (d:=d)) := by
  intro i
  have hi := i.isLt
  apply Fin.ext
  simp only [pair]
  split_ifs <;> simp_all <;> omega
theorem link_inv : Function.Involutive (link (d:=d)) := by
  intro i
  have hi := i.isLt
  apply Fin.ext
  simp only [link,lone]
  split_ifs <;> simp_all <;> (try omega)
  · expose_names
    have e : i.val-1=0 := by assumption
    omega
  · contradiction
def pairEq : Fin d ≃ Fin d := ⟨pair,pair,pair_inv,pair_inv⟩
def linkEq : Fin d ≃ Fin d := ⟨link,link,link_inv,link_inv⟩

theorem pair_index (i : Fin d) : (pair i).val/2=i.val/2 := by
  unfold pair;split_ifs <;> simp_all <;> omega
theorem pair_lone (i : Fin d) : lone (pair i) ↔ lone i := by
  unfold pair lone;split_ifs <;> simp_all <;> omega
theorem pair_fixed (i : Fin d) : pair i=i ↔ lone i := by
  simp only [Fin.ext_iff,pair,lone];split_ifs <;> simp_all <;> omega
theorem pair_parity (i : Fin d) (h : ¬lone i) : (pair i).val%2 ≠ i.val%2 := by
  unfold pair;unfold lone at h;split_ifs <;> simp_all <;> omega
theorem next_pair (i j : Fin d) (h : i.val+1=j.val) (he:i.val%2=0) : pair i=j := by
  simp only [Fin.ext_iff,pair];split_ifs <;> simp_all
theorem next_link (i j : Fin d) (h : i.val+1=j.val) (he:i.val%2=1) (hj:¬lone j) :
    link i=j := by
  unfold lone at hj
  simp only [Fin.ext_iff,link,lone];split_ifs <;> simp_all <;> omega
theorem lone_link_zero (i : Fin d) (h : lone i) (_hd : 2≤d) : (link i).val=0 := by
  simp only [link,lone] at *;split_ifs <;> simp_all

#print axioms link_inv
end QuantumPublicationTargets.ChainIndices
