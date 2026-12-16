import RankClosureRationalHeight
import RankClosureInstrument

/-! Exact Gaussian-rational minimal Kraus representations belonging to an
extreme point of the full operational instrument set, not just a Choi witness. -/
set_option warningAsError true
set_option maxHeartbeats 750000
namespace RankClosure.Grid
open Matrix Set
open scoped BigOperators Matrix ComplexOrder

theorem extreme_instrument_common_bounded_kraus {ι : Type*} [Fintype ι]
    (d : ℕ) (b r : ι→ℕ) (hd : 0<d) (hb : ∀ i,0<b i) (hn : d≤∑ i,b i*r i)
    (hs : ∑ i,r i^2≤d^2) (hm : ∀ i j,i≠j → b j=1 → r i≤b i*(d-r j)) :
    let N:=∑ i,b i*r i
    let S:=∑ i,r i^2
    let D:ℕ:=(N*(1+4*N*S))^N
    ∃ K : ∀ i,Fin (r i)→ Matrix (Fin (b i)) (Fin d) ℂ, ∃ T:ℤ, 0<T ∧ T≤(D:ℤ)^2 ∧
      (∀ i a t j,∃ p q : ℤ, |p|≤(D:ℤ)^2 ∧ |q|≤(D:ℤ)^2 ∧
        (K i a t j).re=(p:ℝ)/(T:ℝ) ∧ (K i a t j).im=(q:ℝ)/(T:ℝ)) ∧
      (fun i=>krausMap (K i))∈(instrumentSet d b).extremePoints ℝ ∧
      ∀ i,IsLeast {m:ℕ| ∃ T : Fin m→Matrix (Fin (b i)) (Fin d) ℂ, krausMap (K i)=krausMap T} (r i) := by
  dsimp only
  obtain ⟨W,T,hT,hBound,hQ,hnW,hI⟩ := bounded_height_normalized_instrument d b r hd hb hn hs hm
  let K (i:ι) (a:Fin (r i)) : Matrix (Fin (b i)) (Fin d) ℂ := fun t j=>star (W ⟨i,t⟩ a j)
  let Φ (i:ι) := krausMap (K i)
  let E (i:ι) : Matrix (Fin (b i)×Fin d) (Fin (b i)×Fin d) ℂ := (tagFrame (r:=fun i=>Fin (r i)) b W i)ᴴ*tagFrame (r:=fun i=>Fin (r i)) b W i
  have hEC : ∀ i,choiOf (Φ i)=E i := by
    intro i
    rw [show Φ i=krausMap (K i) from rfl,choiOf_krausMap]
    ext p q
    simp [E,K,tagFrame,Matrix.mul_apply,Matrix.conjTranspose_apply]
  obtain ⟨hE,hR⟩ := extreme_choi_of_normalized_frame (r:=fun i=>Fin (r i)) b W hnW hI
  have hE' : instrumentEquiv d b Φ=E := funext hEC
  have hΦ : Φ∈(instrumentSet d b).extremePoints ℝ := by
    apply (instrumentEquiv d b).injective.mem_set_image.mp
    rw [image_extreme_instruments,hE']
    exact hE
  refine ⟨K,T,hT,hBound,?_,hΦ,?_⟩
  · intro i a t j
    obtain ⟨p,q,hp,hq,hpr,hqr⟩ := hQ ⟨i,t⟩ a j
    exact ⟨p,-q,hp,by simpa using hq,by simp [K,hpr,hqr,neg_div]⟩
  · intro i
    have hr : (choiOf (Φ i)).rank=r i := by rw [hEC]; simpa [E] using hR i
    have hh := isLeast_kraus_size (Φ i) (kraus_completelyPositive (K i))
    rw [hr] at hh; exact hh

#print axioms extreme_instrument_common_bounded_kraus
end RankClosure.Grid
