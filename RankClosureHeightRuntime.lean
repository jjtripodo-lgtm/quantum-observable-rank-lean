import RankClosureCayleyHeight

/-! The bounded rational entries share an integer denominator, so its bit cost
need not be paid separately when taking sums of Kraus products. -/
set_option warningAsError true
namespace RankClosure.Grid
open Matrix
open scoped BigOperators Matrix

theorem finite_cayley_rational_height {m n:Type*} [Fintype m] [LinearOrder m] (e:n ↪ m)
    (f:m×m→ℝ) (B:ℕ) (hf:∀ z,∃ k:Fin (B+1), f z=(k.val:ℝ)) :
    let N:=Fintype.card m
    let D : ℕ:=(N*(1+2*B))^N
    let W:=cayleyStack (skewReal f) (coordinateStack e)
    ∃ t:ℤ,0<t ∧ t≤(D:ℤ)^2 ∧ ∀ i j,∃ p q:ℤ,|p|≤(D:ℤ)^2 ∧ |q|≤(D:ℤ)^2 ∧
      (W i j).re=(p:ℝ)/(t:ℝ) ∧ (W i j).im=(q:ℝ)/(t:ℝ) := by
  dsimp only
  let N:=Fintype.card m
  let D:ℕ:=(N*(1+2*B))^N
  let H:ℕ:=N.factorial*(1+2*B)^N
  have hHD:H≤D:=by simpa only [H,D,mul_pow] using Nat.mul_le_mul_right ((1+2*B)^N) (Nat.factorial_le_pow N)
  let z := (1-skewReal f).det
  let A := cayleyNum (skewReal f) (coordinateStack e)
  let W := cayleyStack (skewReal f) (coordinateStack e)
  obtain ⟨hnz,hzi,hzH,hA⟩ := cayley_num_den_height e f B hf
  have hzD : ‖z‖≤(D:ℝ) := hzH.trans (by exact_mod_cast hHD)
  obtain ⟨_,_,t,ht,ht0,_,_,htD,_,_⟩ :=
    rationalize_gaussian_ratio 0 z gaussianZ.zero_mem hzi hnz D (by simp) hzD
  refine ⟨t,ht0,htD,?_⟩
  intro i j
  have ha:=hA i j
  obtain ⟨p,q,u,hu,_,hp,hq,_,hr,hi⟩ :=
    rationalize_gaussian_ratio (A i j) z ha.1 hzi hnz D (ha.2.trans (by exact_mod_cast hHD)) hzD
  have hut:u=t:=by exact_mod_cast hu.symm.trans ht
  subst u
  have hn := congrFun (congrFun (cayleyNum_eq _ (skewReal_skew f) (coordinateStack e)) i) j
  change A i j=z*W i j at hn
  have he:A i j/z=W i j:=by rw [hn]; exact mul_div_cancel_left₀ _ (show z≠0 from hnz)
  rw [he] at hr hi
  exact ⟨p,q,hp,hq,hr,hi⟩

#print axioms finite_cayley_rational_height
end RankClosure.Grid
