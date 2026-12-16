import RankClosureRational
import RankClosureHeightRuntime

/-! All-profile all-entry common denominator and explicit polynomial-bit
bound for a trace-normalized physical instrument certificate. -/
set_option warningAsError true
set_option maxHeartbeats 600000
namespace RankClosure.Grid
open Matrix
open scoped BigOperators Matrix ComplexOrder

theorem bounded_height_normalized_instrument {ι : Type*} [Fintype ι]
    (d : ℕ) (b r : ι→ℕ) (hd : 0<d) (hb : ∀ i,0<b i) (hn : d≤∑ i,b i*r i)
    (hs : ∑ i,r i^2≤d^2) (hm : ∀ i j,i≠j → b j=1 → r i≤b i*(d-r j)) :
    let N:=∑ i,b i*r i
    let S:=∑ i,r i^2
    let D:ℕ:=(N*(1+4*N*S))^N
    ∃ K : ∀ t : FlagSlots b,Matrix (Fin (r t.1)) (Fin d) ℂ, ∃ T:ℤ,0<T ∧ T≤(D:ℤ)^2 ∧
      (∀ t a j,∃ p q : ℤ,|p|≤(D:ℤ)^2 ∧ |q|≤(D:ℤ)^2 ∧
        (K t a j).re=(p:ℝ)/(T:ℝ) ∧ (K t a j).im=(q:ℝ)/(T:ℝ)) ∧
      (∑ t,(K t)ᴴ*K t=1) ∧
      Function.Injective (fun H : ∀ i,Matrix (Fin (r i)) (Fin (r i)) ℂ=>∑ t,(K t)ᴴ*H t.1*K t) := by
  dsimp only
  obtain ⟨K,⟨ord,e,f,hf,hK⟩,_,hN,hS⟩:=bounded_cayley_rational_normalized_instrument d b r hd hb hn hs hm
  letI := ord
  letI : DecidableEq (CayleyRow b r):=ord.toDecidableEq
  let N:=∑ i,b i*r i
  let S:=∑ i,r i^2
  have hcard : Fintype.card (CayleyRow b r)=N := by simp [N,CayleyRow,Fintype.card_sigma,Fintype.sum_sigma]
  have h := finite_cayley_rational_height e f (2*N*S) hf
  dsimp only at h
  rw [hcard,←hK] at h
  have hh:2*(2*N*S)=4*N*S:=by ring
  rw [hh] at h
  obtain ⟨T,hT,hB,hentries⟩:=h
  exact ⟨K,T,hT,hB,fun t a j=>hentries ⟨t,a⟩ j,hN,hS⟩

#print axioms bounded_height_normalized_instrument
end RankClosure.Grid
