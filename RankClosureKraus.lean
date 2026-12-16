module
public import RankClosureChoiMap

@[expose] public section

/-! Finite Kraus/Choi correspondence, proved against actual matrix amplifications. -/

namespace RankClosure
open Matrix
open scoped BigOperators Matrix ComplexOrder

def krausMap {a : Type*} [Fintype a] {d b : ℕ} (K : a → Matrix (Fin b) (Fin d) ℂ) : QMap d b where
  toFun A := ∑ j,K j * A * (K j)ᴴ
  map_add' A B := by simp [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c A := by simp [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem choiOf_krausMap {a : Type*} [Fintype a] {d b : ℕ} (K : a → Matrix (Fin b) (Fin d) ℂ) :
    choiOf (krausMap K) = (fun (p q : Fin b×Fin d) => ∑ j, K j p.1 p.2 * star (K j q.1 q.2)) := by
  ext ⟨t,x⟩ ⟨s,y⟩
  simp [choiOf,krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,
    Matrix.conjTranspose_apply,ite_and]

def liftKraus {d b : ℕ} (k : ℕ) (K : Matrix (Fin b) (Fin d) ℂ) :
    Matrix (Fin k×Fin b) (Fin k×Fin d) ℂ := fun p q=> if p.1=q.1 then K p.2 q.2 else 0

theorem amplification_kraus {a : Type*} [Fintype a] {d b : ℕ} (K : a → Matrix (Fin b) (Fin d) ℂ)
    (k : ℕ) (A : Matrix (Fin k×Fin d) (Fin k×Fin d) ℂ) :
    amplification k (krausMap K) A = ∑ j,liftKraus k (K j)*A*(liftKraus k (K j))ᴴ := by
  ext ⟨u,t⟩ ⟨v,s⟩
  simp only [amplification,krausMap,LinearMap.coe_mk,AddHom.coe_mk, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,liftKraus,
    Fintype.sum_prod_type,Finset.sum_ite_irrel,Finset.sum_mul,apply_ite (starRingEnd ℂ)]

theorem kraus_completelyPositive {a : Type*} [Fintype a] {d b : ℕ} (K : a → Matrix (Fin b) (Fin d) ℂ) :
    completelyPositive (krausMap K) := by
  intro k A h
  rw [amplification_kraus]
  exact Matrix.posSemidef_sum Finset.univ (fun j _ => h.mul_mul_conjTranspose_same (liftKraus k (K j)))

theorem exists_minimal_kraus_of_choi_pos {d b : ℕ} (Φ : QMap d b) (h : (choiOf Φ).PosSemidef) :
    ∃ K : Fin (choiOf Φ).rank → Matrix (Fin b) (Fin d) ℂ, Φ = krausMap K := by
  obtain ⟨F,hF,_⟩ := exists_minimal_gram (choiOf Φ) h
  let K : Fin (choiOf Φ).rank → Matrix (Fin b) (Fin d) ℂ := fun a t x=> star (F a (t,x))
  refine ⟨K,(choiEquiv d b).injective ?_⟩
  change choiOf Φ=choiOf (krausMap K)
  rw [choiOf_krausMap]
  refine hF.trans ?_
  ext p q
  simp [K,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem completelyPositive_iff_choi_pos {d b : ℕ} (Φ : QMap d b) :
    completelyPositive Φ ↔ (choiOf Φ).PosSemidef := by
  refine ⟨choi_pos_of_completelyPositive Φ,?_⟩
  intro h
  obtain ⟨K,hK⟩ := exists_minimal_kraus_of_choi_pos Φ h
  rw [hK]; exact kraus_completelyPositive K


theorem choi_rank_le_of_kraus {m d b : ℕ} (K : Fin m → Matrix (Fin b) (Fin d) ℂ) :
    (choiOf (krausMap K)).rank ≤ m := by
  let F : Matrix (Fin m) (Fin b×Fin d) ℂ := fun j p=>star (K j p.1 p.2)
  have h : choiOf (krausMap K)=Fᴴ*F := by
    rw [choiOf_krausMap]
    ext p q
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change K j p.1 p.2 * star (K j q.1 q.2) =
      star (star (K j p.1 p.2)) * star (K j q.1 q.2)
    rw [star_star]
  rw [h,Matrix.rank_conjTranspose_mul_self]
  simpa only [Fintype.card_fin] using F.rank_le_card_height

/-- Exact minimal number of conjugations in any Kraus representation. -/
theorem isLeast_kraus_size {d b : ℕ} (Φ : QMap d b) (h : completelyPositive Φ) :
    IsLeast {m : ℕ | ∃ K : Fin m → Matrix (Fin b) (Fin d) ℂ, Φ=krausMap K} (choiOf Φ).rank := by
  refine ⟨exists_minimal_kraus_of_choi_pos Φ (choi_pos_of_completelyPositive Φ h),?_⟩
  rintro m ⟨K,rfl⟩
  exact choi_rank_le_of_kraus K

#print axioms isLeast_kraus_size

#print axioms completelyPositive_iff_choi_pos
#print axioms exists_minimal_kraus_of_choi_pos
end RankClosure
