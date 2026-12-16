import RankClosureRandomPolynomial
import RankClosureCayleyBound

/-! One fixed low-total-degree test that can fail on every bad physical Cayley
grid point, valid both at real and complex formal parameter values. -/
set_option warningAsError true
set_option maxHeartbeats 550000
namespace RankClosure.Grid
open Matrix MvPolynomial
open scoped BigOperators Matrix

theorem cayley_rank_polynomial {ι n v : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {b r:ι→ℕ} [LinearOrder (CayleyRow b r)] (k:CayleyRow b r×CayleyRow b r→v)
    (J:Matrix (CayleyRow b r) n ℂ) (f₀:v→ℝ)
    (h₀:Function.Injective (stackSynth (cayleyStack (skewReal (f₀ ∘ k)) J)).mulVec) :
    ∃ P:MvPolynomial v ℂ,P≠0 ∧ P.totalDegree≤
      2*Fintype.card (CayleyRow b r)*Fintype.card (CoeffCells (fun i=>Fin (r i))) ∧
      ∀ f:v→ℝ, eval (fun j=>(f j:ℂ)) P≠0 →
        Function.Injective (stackSynth (cayleyStack (skewReal (f ∘ k)) J)).mulVec := by
  letI : DecidableEq (CoeffCells (fun i=>Fin (r i))) := Classical.decEq _
  letI : DecidableEq (CayleyRow b r) := (inferInstance : LinearOrder (CayleyRow b r)).toDecidableEq
  let N:=Fintype.card (CayleyRow b r)
  let S:=Fintype.card (CoeffCells (fun i=>Fin (r i)))
  let A := cayleyNum (skewMv k) (J.map C)
  let M := mvStackSynth (b:=b) (r:=r) A
  have hnum : Function.Injective (stackSynth (cayleyNum (skewReal (f₀∘k)) J)).mulVec := by
    rw [cayleyNum_eq _ (skewReal_skew _)]
    exact (injective_synthesis_smul _ (skew_denom_unit _ (skewReal_skew _)).ne_zero).mpr h₀
  obtain ⟨L,hL⟩:=exists_left_test _ hnum
  let P:=((L.map C)*M).det
  have hE(f:v→ℝ) : eval (fun j=>(f j:ℂ)) P=(L*stackSynth (cayleyNum (skewReal (f∘k)) J)).det := by
    let φ:=eval (fun j=>(f j:ℂ))
    change φ (((L.map C)*M).det)=_
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul]
    have hl:(L.map (C : ℂ→+*MvPolynomial v ℂ)).map φ=L := by ext i j;exact eval_C (L i j)
    rw [hl]
    have ha : A.map φ = cayleyNum (skewReal (f∘k)) J := by
      dsimp only [A]
      rw [cayleyNum_map,skewMv_eval]
      congr 1;ext i j;exact eval_C (J i j)
    have hm := mvStackSynth_eval (b:=b) (r:=r) A f
    change M.map φ = stackSynth (A.map φ) at hm
    rw [hm,ha]
  refine ⟨P,?_,?_,?_⟩
  · intro hp;have ht:=hE f₀;simp [hp,hL] at ht
  · have hM (x:n×n) (y : CoeffCells (fun i=>Fin (r i))) : (M x y).totalDegree≤2*N :=
        mvStackSynth_degree (b:=b) (r:=r) A N (cayleyMv_degree k J) x y
    have hc (x y:CoeffCells (fun i=>Fin (r i))) : (((L.map C)*M : Matrix (CoeffCells (fun i=>Fin (r i))) (CoeffCells (fun i=>Fin (r i))) (MvPolynomial v ℂ)) x y).totalDegree≤2*N := by
      rw [Matrix.mul_apply];apply mvd_sum_le;intro z _
      exact (totalDegree_mul ..).trans (by simpa using hM z y)
    change ((L.map C)*M).det.totalDegree≤_
    exact (mvd_det_le _ _ hc).trans_eq (Nat.mul_comm _ _)
  · intro f hf
    rw [hE] at hf
    have hh:=injective_of_det_left_test _ _ hf
    rw [cayleyNum_eq _ (skewReal_skew _)] at hh
    exact (injective_synthesis_smul _ (skew_denom_unit _ (skewReal_skew _)).ne_zero).mp hh

#print axioms cayley_rank_polynomial
end RankClosure.Grid
