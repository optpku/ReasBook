/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_4_2_PartialFactoring

/-!
# The square-free small-prime divisor product `Q'_p(y)` (Exercise 11.6.13, source Exercise 11.14)

Source (Shoup, Exercise 11.14, continuing Exercise 11.13): for a prime `p` with `p - 1` factored as
`q₁^{e₁} ⋯ q_r^{e_r}`, let `Q'_p(y)` be the product of all primes `qᵢ` dividing `p - 1` with
`qᵢ ≤ y`; then `Q'_p(y) ∣ Q_p(y)`.

This module owns the concrete `ℕ`-valued datum `Nat.primeDivisorProductUpTo p y` (the source's
`Q'_p(y)`) together with its defining equation, the source's divisibility note into
`DiscreteLog.Qp p y`, and the elementary log bound `log Q'_p(y) ≤ log y`. The datum is a
square-free product (no exponents), in contrast to the prime-power product `DiscreteLog.Qp`.
Statements only; every theorem-like body is exactly `:= sorry`.
-/

@[expose] public section

namespace Nat

/-- The source quantity `Q'_p(y)`: the product of the distinct primes `q` dividing `p - 1` with
`q ≤ y`. Explicit `ℕ`-valued data, built as a `Finset` product over the support of
`Nat.factorization (p - 1)` filtered by `q ≤ y`; no prime power `q ^ e` occurs. -/
def primeDivisorProductUpTo (p y : ℕ) : ℕ :=
  ∏ q ∈ (p - 1).factorization.support.filter (fun q => q ≤ y), q

/-- Defining equation of `primeDivisorProductUpTo`: it is the `Finset` product of the primes
`q ≤ y` dividing `p - 1`, i.e. the source's `Q'_p(y) = ∏_{qᵢ ≤ y} qᵢ`. -/
theorem primeDivisorProductUpTo_def (p y : ℕ) :
    primeDivisorProductUpTo p y
      = ∏ q ∈ (p - 1).factorization.support.filter (fun q => q ≤ y), q :=
  rfl

/-- The source's note `Q'_p(y) ∣ Q_p(y)`: the square-free product of the primes `q ≤ y` dividing
`p - 1` divides the product of the corresponding prime powers `q ^ (p - 1).factorization q`. -/
theorem primeDivisorProductUpTo_dvd_Qp (p y : ℕ) :
    primeDivisorProductUpTo p y ∣ DiscreteLog.Qp p y :=
  sorry

/-- For `2 ≤ y` every prime factor `q` of the source quantity `Q'_p(y)` satisfies `q ≤ y`. -/
theorem primeFactors_le {p y : ℕ} (hy : 2 ≤ y) :
    ∀ q ∈ (primeDivisorProductUpTo p y).primeFactors, q ≤ y :=
  sorry

/-- For `2 ≤ y` the source quantity `Q'_p(y)` is nonzero. -/
theorem primeDivisorProductUpTo_ne_zero {p y : ℕ} (hy : 2 ≤ y) :
    primeDivisorProductUpTo p y ≠ 0 :=
  sorry

/-- The elementary upper half of the estimate: for a prime `p` and `2 ≤ y`, the source quantity
satisfies `log Q'_p(y) ≤ log y`. -/
theorem log_primeDivisorProductUpTo_le_log {p y : ℕ} (hp : p.Prime) (hy : 2 ≤ y) :
    Real.log (primeDivisorProductUpTo p y : ℝ) ≤ Real.log (y : ℝ) :=
  sorry

end Nat
