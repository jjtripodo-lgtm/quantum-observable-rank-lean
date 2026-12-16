import MeasurementChainIndices
set_option linter.unnecessarySeqFocus false
namespace QuantumPublicationTargets.ChainIndices
inductive K where | sp | so | rp | rn | fp | fn
deriving DecidableEq
def K.sw : K→K
| .sp=>.so | .so=>.sp | .rp=>.rn | .rn=>.rp | k=>k
def kind {d:ℕ} (i : Fin d) : K :=
 if i.val=0 then (if d%2=1 then .sp else .fp)
 else if lone i then .so
 else if i.val%2=0 then .rp
 else if i.val+1<d-d%2 then .rn else .fn

theorem kind_link {d:ℕ} (hd:2≤d) (i:Fin d) : kind (link i)=(kind i).sw := by
  have hi := i.isLt
  simp only [link,kind,lone]
  split_ifs <;> first | rfl | (expose_names; simp_all <;> omega)
theorem kind_spec {d:ℕ} (hd:2≤d) (i:Fin d) :
    match kind i with
    | .sp => i.val=0 ∧ ¬lone i
    | .so => lone i
    | .rp | .fp => i.val%2=0 ∧ ¬lone i
    | .rn | .fn => i.val%2=1 ∧ ¬lone i := by
  simp only [kind,lone]
  split_ifs <;> simp_all <;> omega
theorem joined_kind {d:ℕ} (i j:Fin d) (h:i.val+1=j.val) (ho:i.val%2=1) (hj:¬lone j) : kind i=.rn := by
  simp only [kind,lone] at *;split_ifs <;> first | rfl | omega
#print axioms kind_link
end QuantumPublicationTargets.ChainIndices
