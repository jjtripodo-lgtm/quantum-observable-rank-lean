import MeasurementChainKind
import MeasurementChainAxis
import MeasurementMatchingPositive
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.ChainLink
open MatchingMatrices ChainIndices ChainAxis
noncomputable section
variable {d:ℕ}
def wd : K→ℝ
| .sp=> -27/35 | .so=>3/7 | .rp=> -99/101 | .rn=>99/101 | .fp=> -1 | .fn=>1
def wo : K→ℝ
| .sp | .so=>4/7 | .rp | .rn=>20/101 | _=>0
/-- The selected minus-one eigenspace on the odd closing link is spanned by (5,-2). -/
def ad (t:K) : ℝ := match t with | .sp=>25 | .so=>4 | t=>1-wd t
def ao (t:K) : ℝ := match t with | .sp| .so=> -10 | t=> -wo t
def bd (t:K) : ℝ := match t with | .sp | .so=>0 | t=>1+wd t
def bo (t:K) : ℝ := match t with | .sp | .so=>0 | t=>wo t
def ed : K→ℝ | .sp | .so=>1 | _=>0
abbrev eo := ed
def obj (d:ℕ) (m n:K→ℝ) : Sq (Fin d) := band link (m ∘ kind) (n ∘ kind)
abbrev W (d:ℕ) := obj d wd wo
abbrev plusP (d:ℕ) := obj d ad ao
abbrev minusP (d:ℕ) := obj d bd bo
abbrev xP (d:ℕ) := obj d ed eo
noncomputable def X (d:ℕ) : Sq (Fin d) := Y d+Z d+W d
theorem xband (d:ℕ) : X d = band link (fun i=>delta i+wd (kind i)) (wo ∘ kind) := by
  simp only [X,sum_diag,band_diag link,W,obj,band_add,Function.comp_apply,Pi.zero_apply,zero_add]
  rfl
theorem obj_psd (hd:2≤d) (m n:K→ℝ) (hs:∀k,n k.sw=n k) (hp:∀k,0≤m k)
    (hm:∀k,n k^2≤m k*m k.sw) : (obj d m n).PosSemidef := by
  apply localPSD linkEq link_inv _ _ (fun i=>by dsimp [linkEq];rw [kind_link hd];exact hs _)
    (fun i=>hp _)
  intro i
  change n (kind i)^2≤m (kind i)*m (kind (link i))
  rw [kind_link hd];exact hm _
theorem wHerm (hd:2≤d) : (W d).IsHermitian := by
  apply herm link link_inv
  intro i
  simp only [Function.comp_apply,kind_link hd]
  cases kind i <;> rfl
theorem parentPSD (hd:2≤d) : (plusP d).PosSemidef ∧ (minusP d).PosSemidef ∧ (xP d).PosSemidef := by
  refine ⟨obj_psd hd _ _ ?_ ?_ ?_,obj_psd hd _ _ ?_ ?_ ?_,obj_psd hd _ _ ?_ ?_ ?_⟩ <;>
    intro k <;> cases k <;> norm_num [ad,ao,bd,bo,ed,eo,wd,wo,K.sw]
theorem wPSD (hd:2≤d) : (1+W d).PosSemidef ∧ (1-W d).PosSemidef := by
  have hp : 1+W d=obj d (fun k=>1+wd k) wo := by
    simp only [W,obj,band_one link,band_add,Pi.one_apply,Pi.zero_apply,zero_add,Function.comp_def]
  have hn : 1-W d=obj d (fun k=>1-wd k) (fun k=> -wo k) := by
    simp only [W,obj,sub_eq_add_neg,band_one link,band_neg,band_add,Pi.one_apply,Pi.zero_apply,zero_add,Function.comp_def]
  rw [hp,hn]
  refine ⟨obj_psd hd _ _ ?_ ?_ ?_,obj_psd hd _ _ ?_ ?_ ?_⟩ <;>
    intro k <;> cases k <;> norm_num [K.sw,wd,wo]

theorem xbound (hd:2≤d) (i:Fin d) : |wo (kind i)|+|delta i+wd (kind i)|≤1 := by
  have hs:=kind_spec hd i
  obtain ⟨hlo,hhi⟩:=gamma_bounds i
  cases hk : kind i <;> rw [hk] at hs <;> dsimp only at hs
  · have e : (i.val/2:ℕ)=0 := by simp [hs.1]
    norm_num [delta,hs.2,ChainAxis.diag,hs.1,gamma,e,wd,wo]
  · norm_num [delta,hs,wd,wo]
  all_goals simp only [delta,hs.2,if_false,ChainAxis.diag,hs.1] <;> norm_num [wd,wo] <;>
    first | (rw [abs_of_nonneg (by linarith)];linarith) | (rw [abs_of_nonpos (by linarith)];linarith) | linarith
theorem xPSD (hd:2≤d) : (1+X d).PosSemidef ∧ (1-X d).PosSemidef := by
  rw [xband,band_one link,sub_eq_add_neg,band_neg,band_add,band_add]
  constructor <;>
    apply dominant linkEq link_inv <;> intro i <;> dsimp only [linkEq,Pi.one_apply,Pi.zero_apply,Function.comp_apply] <;>
    simp only [kind_link hd,zero_add]
  · change wo (kind (link i))=wo (kind i)
    rw [kind_link hd];cases kind i <;> rfl
  · have h:=xbound hd i; linarith [neg_abs_le (delta i+wd (kind i))]
  · change -wo (kind (link i))= -wo (kind i)
    rw [kind_link hd];cases kind i <;> rfl
  · have h:=xbound hd i;rw [abs_neg];linarith [le_abs_self (delta i+wd (kind i))]
#print axioms wPSD
#print axioms xPSD
end
end QuantumPublicationTargets.ChainLink
