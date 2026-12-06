/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_2_SingularSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Euler factors and the Dickson density constant `D`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Exercise 5.26 (item label "Exercise 5.9.3"): the constant `D` of Conjecture 5.25 is the
Euler product `∏_p (1 - ω(p) / p) / (1 - 1 / p)^k` over the primes `p`, with local factor
`ω(p) = Nat.dicksonOmega a b p`.

This module owns the concrete named data of `D`: the real local factor `Nat.dicksonEulerFactor`
(whose defining formula is identical to the summand of `Nat.dicksonSingularSeries`) and the
prime-indexed infinite product `Nat.dicksonEulerProduct` over mathlib's prime subtype
`Nat.Primes`. The project constant `Nat.dicksonSingularSeries` is the `tsum` of the same factor
expression; it is a different operation from `Nat.dicksonEulerProduct`, and the two agree only under
the explicit multiplicability hypothesis `Nat.dicksonSingularSeries_eq_dicksonEulerProduct`. The
multiplicative product `Nat.dicksonEulerProduct` is the owner used for the statement of `0 < D < ∞`.
-/

namespace Nat

open scoped BigOperators

@[expose] public section

/-- The Euler factor `(1 - ω(p) / p) / (1 - 1 / p)^k` of the Dickson density constant at the
integer `p`, where `ω(p) = Nat.dicksonOmega a b p` is the local factor of Conjecture 5.9.2. This is
the concrete real-valued summand of `Nat.dicksonSingularSeries` and the factor of
`Nat.dicksonEulerProduct`. -/
noncomputable def dicksonEulerFactor {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) : ℝ :=
  (1 - (dicksonOmega a b p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k

/-- Defining unfolding of `Nat.dicksonEulerFactor`: the Euler factor is
`(1 - ω(p) / p) / (1 - 1 / p)^k`. -/
theorem dicksonEulerFactor_def {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) :
    dicksonEulerFactor a b p =
      (1 - (dicksonOmega a b p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k :=
  sorry

/-- Positivity of the Euler factor at a prime `p` with `ω(p) < p`: the numerator
`1 - ω(p) / p` is positive and the denominator `(1 - 1 / p)^k` is positive. No positivity or
distinctness of the multipliers is needed for this scalar claim. -/
theorem dicksonEulerFactor_pos {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) {p : ℕ}
    (hp : Nat.Prime p) (hgood : dicksonOmega a b p < p) : 0 < dicksonEulerFactor a b p :=
  sorry

/-- The Dickson density constant `D` of Conjecture 5.25 as the prime-indexed infinite product
`∏' p : Nat.Primes, (1 - ω(p) / p) / (1 - 1 / p)^k` of the Euler factors
`Nat.dicksonEulerFactor`. This is the multiplicative owner of `D`; the project's `tsum` spelling
`Nat.dicksonSingularSeries` agrees with it under the multiplicability hypothesis of
`Nat.dicksonSingularSeries_eq_dicksonEulerProduct`. -/
noncomputable def dicksonEulerProduct {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) : ℝ :=
  ∏' p : Nat.Primes, dicksonEulerFactor a b (p : ℕ)

/-- Defining unfolding of `Nat.dicksonEulerProduct`: `D` is the `tprod` of the Euler factors over
the prime subtype `Nat.Primes`. -/
theorem dicksonEulerProduct_def {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) :
    dicksonEulerProduct a b = ∏' p : Nat.Primes, dicksonEulerFactor a b (p : ℕ) :=
  sorry

/-- Bridge from the project's singular series to the Euler product: when the Euler-factor family is
multiplicable, the `tsum` spelling `Nat.dicksonSingularSeries` and the `tprod` spelling
`Nat.dicksonEulerProduct` of the Dickson density constant coincide. The multiplicability hypothesis
is explicit because the two are different infinite operations; no positivity is assumed. -/
theorem dicksonSingularSeries_eq_dicksonEulerProduct {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hmp : Multipliable fun p : Nat.Primes ↦ dicksonEulerFactor a b (p : ℕ)) :
    dicksonSingularSeries a b = dicksonEulerProduct a b :=
  sorry

end

end Nat
