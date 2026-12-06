/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_8_2
public import Mathlib.GroupTheory.OrderOfElement
@[expose] public section
open Polynomial
namespace ANTLocal.Ch17
def PeriodicFrom {F : Type*} (s : ℕ → F) (pre period : ℕ) : Prop :=
  ∀ n : ℕ, pre ≤ n → s (n+period)=s n
theorem rational_series_period_iff_modular_coincidence {F : Type*} [Field F]
    (s t : F[X]) (ht : t ≠ 0) (hdeg : s.degree < t.degree) (hcop : IsCoprime s t)
    (k k' : ℕ) (hkk' : k < k') :
    PeriodicFrom (rationalCoefficient s t) k (k'-k) ↔ t ∣ s*X^k-s*X^k' := by sorry

theorem rational_series_periods {F : Type*} [Field F] [Fintype F]
    (s t : F[X]) (ht : t ≠ 0) (hdeg : s.degree < t.degree) (hcop : IsCoprime s t) :
    (∃ k k' : ℕ, k < k' ∧ t ∣ s*X^k-s*X^k') ∧
    (∀ k k' : ℕ, k < k' →
      (PeriodicFrom (rationalCoefficient s t) k (k'-k) ↔ t ∣ s*X^k-s*X^k')) ∧
    (¬ (X : F[X]) ∣ t → ∃ u : (AdjoinRoot t)ˣ,
      (u : AdjoinRoot t)=AdjoinRoot.root t ∧ 0 < orderOf u ∧
      PeriodicFrom (rationalCoefficient s t) 0 (orderOf u) ∧
      ∀ p : ℕ, 0 < p → PeriodicFrom (rationalCoefficient s t) 0 p → orderOf u ∣ p) ∧
    ∀ (k : ℕ) (t' : F[X]), t=X^k*t' → ¬ (X : F[X]) ∣ t' →
      ∃ u : (AdjoinRoot t')ˣ, (u : AdjoinRoot t')=AdjoinRoot.root t' ∧
        0 < orderOf u ∧ PeriodicFrom (rationalCoefficient s t) k (orderOf u) ∧
        (∀ j p : ℕ, 0 < p → PeriodicFrom (rationalCoefficient s t) j p → k ≤ j) ∧
        (∀ p : ℕ, 0 < p → PeriodicFrom (rationalCoefficient s t) k p → orderOf u ∣ p) := by sorry
end ANTLocal.Ch17
