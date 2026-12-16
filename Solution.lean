module
public import Mathlib
public import RankClosureClassification
public import RankClosureInstrument

@[expose] public section
namespace RankPaper
open Matrix Set
open scoped BigOperators Matrix ComplexOrder

def povmSet (ι n : Type*) [Fintype ι] [Fintype n] [DecidableEq n] :
    Set (ι → Matrix n n ℂ) :=
  {P | (∀ i, (P i).PosSemidef) ∧ ∑ i, P i = 1}

abbrev QMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev QMap (d b : ℕ) := QMat d →ₗ[ℂ] QMat b

def amplification {d b : ℕ} (k : ℕ) (Φ : QMap d b)
    (A : Matrix (Fin k×Fin d) (Fin k×Fin d) ℂ) : Matrix (Fin k×Fin b) (Fin k×Fin b) ℂ :=
  fun p q=> Φ (A.submatrix (fun x=>(p.1,x)) (fun y=>(q.1,y))) p.2 q.2

def completelyPositive {d b : ℕ} (Φ : QMap d b) : Prop :=
  ∀ (k : ℕ) (A : Matrix (Fin k×Fin d) (Fin k×Fin d) ℂ), A.PosSemidef → (amplification k Φ A).PosSemidef

def krausMap {a : Type*} [Fintype a] {d b : ℕ} (K : a → Matrix (Fin b) (Fin d) ℂ) : QMap d b where
  toFun A := ∑ j,K j * A * (K j)ᴴ
  map_add' A B := by simp [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c A := by simp [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

def instrumentSet {ι : Type*} [Fintype ι] (d : ℕ) (b : ι→ℕ) : Set (∀ i,QMap d (b i)) :=
  {Φ | (∀ i,completelyPositive (Φ i)) ∧ ∀ A : QMat d,(∑ i,(Φ i A).trace)=A.trace}

theorem extreme_povm_rank_profile_iff {ι : Type*} [Fintype ι] (d : ℕ) (r : ι→ℕ) (hd : 0<d) :
    (∃ E : ι → Matrix (Fin d) (Fin d) ℂ,
       E ∈ (povmSet ι (Fin d)).extremePoints ℝ ∧ ∀ i,(E i).rank=r i) ↔
    d≤∑ i,r i ∧ (∀ i j,i≠j → r i+r j≤d) ∧ ∑ i,r i^2≤d^2 := by
  exact RankClosure.extreme_povm_rank_profile_iff d r hd

theorem extreme_instrument_minimal_kraus_rank_profile_iff {ι : Type*} [Fintype ι]
    (d : ℕ) (b r : ι→ℕ) (hd : 0<d) (hb : ∀ i,0<b i) :
    (∃ Φ : ∀ i,QMap d (b i), Φ∈(instrumentSet d b).extremePoints ℝ ∧
      ∀ i, IsLeast {m : ℕ | ∃ K : Fin m → Matrix (Fin (b i)) (Fin d) ℂ, Φ i=krausMap K} (r i)) ↔
    d≤∑ i,b i*r i ∧ ∑ i,r i^2≤d^2 ∧ ∀ i j,i≠j → b j=1 → r i≤b i*(d-r j) := by
  exact RankClosure.extreme_instrument_minimal_kraus_rank_profile_iff d b r hd hb
end RankPaper
