import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped BigOperators

namespace QuantumPublicationTargets

abbrev Sq (I : Type*) := Matrix I I ℂ

-- Positivity is expressed literally via the complex quadratic form and
-- Hermiticity, rather than by an assumed PSD oracle.

def positive {I : Type*} [Fintype I] (A : Sq I) : Prop :=
  (∀ i j, A i j = star (A j i)) ∧
    ∀ x : I → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * A i j * x j).re

def binary {I : Type*} [Fintype I] [DecidableEq I] (A : Sq I) : Prop :=
  positive (1 + A) ∧ positive (1 - A)

def compatible {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (A : Fin k → Sq I) : Prop :=
  ∃ G : (Fin k → Bool) → Sq I,
    (∀ s, positive (G s)) ∧ (∑ s, G s) = 1 ∧
      ∀ i, (∑ s, if s i then G s else -G s) = A i

def pullback {O I E : Type*} [Fintype O] [Fintype E]
    (K : E → Matrix O I ℂ) (A : Sq O) : Sq I :=
  fun x y => ∑ e, ∑ u, ∑ v,
    star (K e u x) * A u v * K e v y

def unitalKraus {O I E : Type*} [Fintype O] [Fintype E]
    [DecidableEq O] [DecidableEq I] (K : E → Matrix O I ℂ) : Prop :=
  pullback K 1 = 1

def fullCode {O I E : Type*} [Fintype I] [DecidableEq O]
    (K : E → Matrix O I ℂ) : Prop :=
  ∃ (J : Matrix I O ℂ) (c : E → ℂ),
    (∀ x y, (∑ i, star (J i x) * J i y) = (if x = y then 1 else 0)) ∧
    (∀ e x y, (∑ i, K e x i * J i y) = (if x = y then c e else 0))

def ancillaKraus {O I E A : Type*} [DecidableEq A]
    (K : E → Matrix O I ℂ) : E → Matrix (O × A) (I × A) ℂ :=
  fun e x y => if x.2 = y.2 then K e x.1 y.1 else 0

def radial {I : Type*} {k : ℕ} (A : Fin k → Sq I) (t : ℝ) :
    Fin k → Sq I := fun i => (t : ℂ) • A i

def radialPreserved {O I E A : Type*}
    [Fintype O] [Fintype I] [Fintype E] [Fintype A]
    [DecidableEq O] [DecidableEq I] [DecidableEq A]
    {k : ℕ} (K : E → Matrix O I ℂ) (B : Fin k → Sq (O × A)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (∀ i, binary (radial B t i)) →
    (compatible (radial B t) ↔
      compatible (fun i => pullback (ancillaKraus (A := A) K) (radial B t i)))

-- Existence of a single bank independent of input and environment dimensions.
-- Exact radial-oracle semantics, not a claim of finite-shot estimation.
def bankExists (d a k : ℕ) : Prop :=
  ∃ B : Fin k → Sq (Fin d × Fin a),
    (∀ i, binary (B i)) ∧
    ∀ (D e : ℕ) (K : Fin e → Matrix (Fin d) (Fin D) ℂ),
      0 < D → 0 < e → unitalKraus K →
        (radialPreserved K B ↔ fullCode K)

def upperTarget : Prop :=
  ∀ d a : ℕ, 2 ≤ d → 1 ≤ a →
    bankExists d a (if d ≤ 2*a then 2 else 3)

-- Same oracle, arbitrary joint pairs on system plus trusted ancilla.
-- Same D; different Kraus representation sizes are allowed.
def pairOracleSame {d a D e f : ℕ}
    (K : Fin e → Matrix (Fin d) (Fin D) ℂ)
    (L : Fin f → Matrix (Fin d) (Fin D) ℂ) : Prop :=
  ∀ B : Fin 2 → Sq (Fin d × Fin a), (∀ i, binary (B i)) →
    (compatible (fun i => pullback (ancillaKraus (A := Fin a) K) (B i)) ↔
     compatible (fun i => pullback (ancillaKraus (A := Fin a) L) (B i)))

def pairLowerTarget : Prop :=
  ∀ d a : ℕ, 1 ≤ a → 2*a < d →
    ∃ (D e f : ℕ)
      (K : Fin e → Matrix (Fin d) (Fin D) ℂ)
      (L : Fin f → Matrix (Fin d) (Fin D) ℂ),
      0 < D ∧ 0 < e ∧ 0 < f ∧
      unitalKraus K ∧ unitalKraus L ∧
      ¬ fullCode K ∧ fullCode L ∧ pairOracleSame (a := a) K L

end QuantumPublicationTargets
