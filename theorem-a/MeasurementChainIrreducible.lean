import MeasurementChainLink
import MeasurementTripleSigns
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.ChainIrreducible
open MatchingMatrices ChainIndices ChainAxis ChainLink TripleSigns MatrixSeparator SupportComplement ExposedSystem

theorem reduces_signs {V:Type*} [Fintype V] (C:Fin 3→Sq V) (B:Sq V) (hb:∀i,C i*B=B*C i)
    (s:Fin 3→Bool) : signSum s C*B=B*signSum s C := by
  rw [signed_mul_right,signed_mul_left]
  simp_rw [hb]

theorem commute_diag {d:ℕ} (B:Sq (Fin d)) (hy:Y d*B=B*Y d) (hz:Z d*B=B*Z d) :
    B=diagonal (fun i=>B i i) := by
  have v : diagonal (fun i:Fin d => (delta i:ℂ))*B=B*diagonal (fun i:Fin d => (delta i:ℂ)) := by
    rw [← sum_diag,Matrix.add_mul,Matrix.mul_add,hy,hz]
  ext i j
  by_cases hh:i=j
  · subst j;simp
  · simp only [diagonal_apply_ne _ hh]
    have z := congrFun (congrFun v i) j
    rw [diagonal_mul,mul_diagonal] at z
    have ne : (delta i:ℂ)≠delta j := by exact_mod_cast (fun e => hh (delta_inj e) : delta i≠delta j)
    exact (mul_eq_zero.mp (show ((delta i:ℂ)-delta j)*B i j=0 by linear_combination z)).resolve_left (sub_ne_zero.mpr ne)

theorem edge {d:ℕ} (B H:Sq (Fin d)) (bd:B=diagonal (fun i=>B i i)) (hc:H*B=B*H)
    (i j:Fin d) (nz:H i j≠0) : B i i=B j j := by
  have h:=hc
  conv at h => lhs;rhs;rw [bd]
  conv at h => rhs;lhs;rw [bd]
  have q:=congrFun (congrFun h i) j
  rw [diagonal_mul,mul_diagonal] at q
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show H i j*(B i i-B j j)=0 by linear_combination -q)).resolve_left nz)

theorem price_scalar {d:ℕ} (hd:2≤d) : scalarCommutant (prices (Y d) (Z d) (W d)) := by
  intro B hb
  let p:=prices (Y d) (Z d) (W d)
  have eq1 : signSum (sg true true false) p=Y d := price_eval .. 
  have eq2 : signSum (sg true false true) p=Z d := price_eval ..
  have eq3 : signSum (sg false true true) p=W d := price_eval ..
  have hy : Y d*B=B*Y d := eq1 ▸ reduces_signs p B hb _
  have hz : Z d*B=B*Z d := eq2 ▸ reduces_signs p B hb _
  have hw : W d*B=B*W d := eq3 ▸ reduces_signs p B hb _
  have bdiag:=commute_diag B hy hz
  let r : Fin d := ⟨0,by omega⟩
  have every : ∀(n:ℕ) (hn:n<d), ¬lone (⟨n,hn⟩:Fin d) →B ⟨n,hn⟩ ⟨n,hn⟩=B r r := by
    intro n
    induction n with
    | zero => intro hn hl; rfl
    | succ n ih =>
      intro hn hl
      let i:Fin d := ⟨n,by omega⟩
      let j:Fin d := ⟨n+1,hn⟩
      have ij:i.val+1=j.val:=rfl
      have ne:i≠j:=by intro e; have hh:=congrArg Fin.val e;dsimp [i,j] at hh;omega
      have hli:¬lone i:=by simp [lone,i];omega
      have v:=ih i.isLt hli
      change B j j=B r r
      apply Eq.trans _ v
      symm
      by_cases he:i.val%2=0
      · apply edge B (Y d) bdiag hy i j
        rw [show Y d i j=(off i:ℂ) by simp [Y,band,ne,next_pair i j ij he]]
        exact_mod_cast (off_pos i hli).ne'
      · have h1:i.val%2=1 := by omega
        apply edge B (W d) bdiag hw i j
        norm_num [W,obj,band,ne,next_link i j ij h1 hl,Function.comp_apply,joined_kind i j ij h1 hl,wo]
  have allv (i:Fin d) : B i i=B r r := by
    by_cases h:lone i
    · have neq:i≠r:=by intro e;subst i;unfold lone at h;dsimp [r] at h;omega
      have ii:i.val≠0 := by intro e;apply neq;exact Fin.ext e
      have kl : kind i=.so := by simp [kind,ii,h]
      have lk : link i=r := Fin.ext (lone_link_zero i h hd)
      apply edge B (W d) bdiag hw i r
      norm_num [W,obj,band,neq,lk,Function.comp_apply,kl,wo]
    · exact every i.val i.isLt h
  refine ⟨B r r,?_⟩
  ext i j
  by_cases e : i=j
  · subst j;simpa using allv i
  · have g:=congrFun (congrFun bdiag i) j;simpa [e,diagonal_apply_ne _ e,Matrix.one_apply] using g

#print axioms price_scalar
end QuantumPublicationTargets.ChainIrreducible
