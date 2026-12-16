module
public import RankClosureKraus

@[expose] public section

/-! Operational terminal theorem: actual complex-linear CP matrix maps at each
flag, with one common trace-preservation law and minimal Kraus cardinalities. -/

namespace RankClosure
open Matrix Set
open scoped BigOperators Matrix ComplexOrder

def totalTraceMap {ι : Type*} [Fintype ι] {d : ℕ} {b : ι→ℕ} (Φ : ∀ i,QMap d (b i)) :
    QMat d →ₗ[ℂ] ℂ := ∑ i,(Matrix.traceLinearMap (Fin (b i)) ℂ ℂ).comp (Φ i)

theorem totalTraceMap_apply {ι : Type*} [Fintype ι] {d : ℕ} {b : ι→ℕ}
    (Φ : ∀ i,QMap d (b i)) (A : QMat d) : totalTraceMap Φ A = ∑ i,(Φ i A).trace := by
  simp [totalTraceMap,LinearMap.sum_apply]

theorem sum_traceOutput_iff_trace_preserving {ι : Type*} [Fintype ι] {d : ℕ} {b : ι→ℕ}
    (Φ : ∀ i,QMap d (b i)) :
    (∑ i,traceOutput (choiOf (Φ i)))=1 ↔ ∀ A : QMat d, (∑ i,(Φ i A).trace)=A.trace := by
  classical
  have hentry (x y : Fin d) : (∑ i,traceOutput (choiOf (Φ i))) x y=
      totalTraceMap Φ (Matrix.single x y 1) := by
    simp [totalTraceMap_apply,Matrix.sum_apply,traceOutput,choiOf,Matrix.trace]
  have hid (x y : Fin d) : (1 : QMat d) x y=(Matrix.single x y (1 : ℂ)).trace := by
    by_cases h : x=y <;> simp [h,Matrix.one_apply]
  constructor
  · intro h A
    have hb (x y : Fin d) : totalTraceMap Φ (Matrix.single x y 1) =
        Matrix.traceLinearMap (Fin d) ℂ ℂ (Matrix.single x y 1) := by
      rw [←hentry,h,hid]; rfl
    suffices hlin : totalTraceMap Φ=Matrix.traceLinearMap (Fin d) ℂ ℂ by
      rw [←totalTraceMap_apply,hlin]; rfl
    ext1 B
    rw [Matrix.matrix_eq_sum_single B]
    simp only [map_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    have heq : Matrix.single x y (B x y)= B x y • (Matrix.single x y 1 : QMat d) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    simp only [heq,map_smul,hb]
  · intro h
    ext x y; rw [hentry,hid,totalTraceMap_apply,h]

def instrumentSet {ι : Type*} [Fintype ι] (d : ℕ) (b : ι→ℕ) : Set (∀ i,QMap d (b i)) :=
  {Φ | (∀ i,completelyPositive (Φ i)) ∧ ∀ A : QMat d,(∑ i,(Φ i A).trace)=A.trace}

noncomputable def instrumentEquiv {ι : Type*} (d : ℕ) (b : ι→ℕ) :
    (∀ i,QMap d (b i)) ≃ₗ[ℝ] (∀ i,ChoiMat d (b i)) :=
  (LinearEquiv.piCongrRight (fun i=>choiEquiv d (b i))).restrictScalars ℝ

theorem image_instrumentSet {ι : Type*} [Fintype ι] (d : ℕ) (b : ι→ℕ) :
    instrumentEquiv d b '' instrumentSet d b = choiSet b (Fin d) := by
  ext E
  obtain ⟨Φ,rfl⟩ := (instrumentEquiv d b).surjective E
  rw [(instrumentEquiv d b).injective.mem_set_image]
  change ((∀ i,completelyPositive (Φ i)) ∧ _) ↔
    ((∀ i,(choiOf (Φ i)).PosSemidef) ∧ (∑ i,traceOutput (choiOf (Φ i)))=1)
  simp only [completelyPositive_iff_choi_pos,sum_traceOutput_iff_trace_preserving]

theorem image_extreme_instruments {ι : Type*} [Fintype ι] (d : ℕ) (b : ι→ℕ) :
    instrumentEquiv d b '' (instrumentSet d b).extremePoints ℝ = (choiSet b (Fin d)).extremePoints ℝ := by
  rw [image_extremePoints, image_instrumentSet]

theorem extreme_instrument_minimal_kraus_rank_profile_iff {ι : Type*} [Fintype ι]
    (d : ℕ) (b r : ι→ℕ) (hd : 0<d) (hb : ∀ i,0<b i) :
    (∃ Φ : ∀ i,QMap d (b i), Φ∈(instrumentSet d b).extremePoints ℝ ∧
      ∀ i, IsLeast {m : ℕ | ∃ K : Fin m → Matrix (Fin (b i)) (Fin d) ℂ, Φ i=krausMap K} (r i)) ↔
    d≤∑ i,b i*r i ∧ ∑ i,r i^2≤d^2 ∧ ∀ i j,i≠j → b j=1 → r i≤b i*(d-r j) := by
  rw [←extreme_choi_rank_profile_iff d b r hd hb]
  have he (Φ : ∀ i,QMap d (b i)) : (instrumentEquiv d b Φ)∈(choiSet b (Fin d)).extremePoints ℝ ↔
      Φ∈(instrumentSet d b).extremePoints ℝ := by
    rw [←image_extreme_instruments, (instrumentEquiv d b).injective.mem_set_image]
  constructor
  · rintro ⟨Φ,hΦ,h⟩
    have hcp : ∀ i,completelyPositive (Φ i) := (mem_extremePoints_iff_left.mp hΦ).1.1
    exact ⟨instrumentEquiv d b Φ,(he Φ).mpr hΦ,fun i=>(isLeast_kraus_size _ (hcp i)).unique (h i)⟩
  · rintro ⟨E,hE,hr⟩
    obtain ⟨Φ,rfl⟩ := (instrumentEquiv d b).surjective E
    have hΦ := (he Φ).mp hE
    have hcp : ∀ i,completelyPositive (Φ i) := (mem_extremePoints_iff_left.mp hΦ).1.1
    refine ⟨Φ,hΦ,fun i=>?_⟩
    rw [←hr i]; exact isLeast_kraus_size _ (hcp i)

#print axioms sum_traceOutput_iff_trace_preserving
#print axioms image_extreme_instruments
#print axioms extreme_instrument_minimal_kraus_rank_profile_iff
end RankClosure
