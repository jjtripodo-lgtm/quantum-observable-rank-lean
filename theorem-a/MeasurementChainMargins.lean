import MeasurementChainIrreducible
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.ChainMargins
open MatchingMatrices ChainIndices ChainAxis ChainLink TripleSigns
variable {d:ℕ}

def eigenSign (b:Bool) : ℂ := if b then 1 else -1
theorem axis_eigen {V:Type*} [Fintype V] [DecidableEq V] (Y:Sq V) (b:Bool) (v:V→ℂ)
    (kill:(if b then 1-Y else 1+Y)*ᵥv=0) : Y*ᵥv=eigenSign b • v := by
  cases b
  · simp only [Bool.false_eq_true,if_false,add_mulVec,one_mulVec] at kill
    simp only [eigenSign,Bool.false_eq_true,if_false,neg_smul,one_smul]
    apply eq_neg_of_add_eq_zero_left; rw [add_comm]; exact kill
  · simp only [if_true,sub_mulVec,one_mulVec] at kill
    simp only [eigenSign,if_true,one_smul]
    exact (sub_eq_zero.mp kill).symm

theorem only_lone (b c:Bool) (v:Fin d→ℂ)
    (p:(if b then 1-Y d else 1+Y d)*ᵥv=0)
    (q:(if c then 1-Z d else 1+Z d)*ᵥv=0) :
    ∀i,¬lone i → v i=0 := by
  have ey:=axis_eigen _ _ _ p
  have ez:=axis_eigen _ _ _ q
  have sum : diagonal (fun i => (delta i:ℂ))*ᵥv=(eigenSign b+eigenSign c) • v := by
    rw [← sum_diag,add_mulVec,ey,ez,add_smul]
  intro i hi
  have a := congrFun sum i
  rw [mulVec_diagonal] at a
  change (delta i:ℂ)*v i=(eigenSign b+eigenSign c)*v i at a
  have ne : (delta i:ℂ)≠eigenSign b+eigenSign c := by
    obtain ⟨p1,p2⟩:=gamma_bounds i
    intro he
    have hh:=congrArg Complex.re he
    cases b <;> cases c <;> simp [eigenSign,delta,hi,ChainAxis.diag] at hh <;> split_ifs at hh <;> linarith
  exact (mul_eq_zero.mp (show ((delta i:ℂ)-(eigenSign b+eigenSign c))*v i=0 by linear_combination a)).resolve_left (sub_ne_zero.mpr ne)

theorem final_catch (hd:2≤d) (v:Fin d→ℂ) (only:∀i,¬lone i→v i=0)
    (hh:(1+Y d)*ᵥv=0 ∨ (1-Z d)*ᵥv=0 ∨ plusP d*ᵥv=0 ∨ xP d*ᵥv=0) : v=0 := by
  funext i
  change v i=0
  by_cases hl:lone i
  · have hi:i.val≠0:=by unfold lone at hl;omega
    have hp:pair i=i:=(pair_fixed i).mpr hl
    have hs:kind i=.so:=by simp [kind,hi,hl]
    have r:lone (link i) → False := by
      have h0:=lone_link_zero i hl hd
      unfold lone;omega
    have rv:=only (link i) r
    rcases hh with eq|eq|eq|eq
    · have e:=congrFun eq i
      simp only [add_mulVec,one_mulVec,Pi.add_apply,Pi.zero_apply,Y,action,ydiag,off,hl,if_true] at e
      norm_num at e
      exact e
    · have e:=congrFun eq i
      simp only [sub_mulVec,one_mulVec,Pi.sub_apply,Pi.zero_apply,Z,action,zdiag,off,hl,if_true] at e
      norm_num at e
      exact e
    · have e:=congrFun eq i
      simp [plusP,obj,action,Function.comp_apply,hs,ad,ao,rv] at e
      exact e
    · have e:=congrFun eq i
      simpa [xP,obj,action,Function.comp_apply,hs,ed,eo,rv] using e
  · exact only i hl

theorem sectors (hd:2≤d) (i:Fin 3) (b:Bool) (v:Fin d→ℂ)
    (h:∀s,s i=b → frame (Y d) (Z d) (plusP d) (minusP d) (xP d) s *ᵥv=0) : v=0 := by
  -- For each coordinate and sign take one Y branch, one Z branch, and
  -- one of the four catches. These are all parents in the same sector.
  fin_cases i <;> cases b
  · exact final_catch hd v (only_lone false false v (h (sg false false true) rfl) (h (sg false true false) rfl)) ((Or.inl) (h (sg false false true) rfl))
  · exact final_catch hd v (only_lone true true v (h (sg true true false) rfl) (h (sg true false true) rfl)) ((Or.inr ∘ Or.inl) (h (sg true false true) rfl))
  · exact final_catch hd v (only_lone false true v (h (sg false false true) rfl) (h (sg true false true) rfl)) ((Or.inl) (h (sg false false true) rfl))
  · exact final_catch hd v (only_lone true false v (h (sg true true false) rfl) (h (sg false true false) rfl)) ((Or.inr ∘ Or.inr ∘ Or.inl) (h (sg false true true) rfl))
  · exact final_catch hd v (only_lone true false v (h (sg true true false) rfl) (h (sg false true false) rfl)) ((Or.inr ∘ Or.inr ∘ Or.inr) (h (sg false false false) rfl))
  · exact final_catch hd v (only_lone false true v (h (sg false false true) rfl) (h (sg true false true) rfl)) ((Or.inl) (h (sg false false true) rfl))

#print axioms sectors
end QuantumPublicationTargets.ChainMargins
