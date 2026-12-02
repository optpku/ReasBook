/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.Polynomial.Sharpness

@[expose] public section

open Polynomial

/- Sharpness after Remark 1.1. The explicit extremal family `(X - 1) * (X + 1) ^ s`. -/
#check (Polynomial.sharpnessPolynomial : ℕ → ℂ[X])

/- Evaluation of the explicit sharpness polynomial. -/
#check (Polynomial.sharpnessPolynomial_eval : ∀ (s : ℕ) (z : ℂ),
  (Polynomial.sharpnessPolynomial s).eval z = (z - 1) * (z + 1) ^ s)

/- The sharpness polynomial is nonzero for every natural exponent. -/
#check (Polynomial.sharpnessPolynomial_ne_zero : ∀ s : ℕ,
  Polynomial.sharpnessPolynomial s ≠ 0)

/- The distinct roots are `1` and `-1` for positive `s`. -/
#check (Polynomial.sharpnessPolynomial_rootSet : ∀ s : ℕ, 0 < s →
  (Polynomial.sharpnessPolynomial s).rootSet ℂ = {1, -1})

/- The explicit example has degree `s + 1`. -/
#check (Polynomial.sharpnessPolynomial_natDegree : ∀ s : ℕ, 0 < s →
  (Polynomial.sharpnessPolynomial s).natDegree = s + 1)

/- All roots of the explicit example lie in the closed unit disk. -/
#check (Polynomial.sharpnessPolynomial_rootSet_subset : ∀ s : ℕ, 0 < s →
  (Polynomial.sharpnessPolynomial s).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)

/- The `s`-fold ordinary derivative is `s! * ((s + 1) * X + s - 1)`. -/
#check (Polynomial.sharpnessPolynomial_iterate_derivative : ∀ s : ℕ, 0 < s →
  derivative^[s] (Polynomial.sharpnessPolynomial s) =
    C (Nat.factorial s : ℂ) * (C ((s : ℂ) + 1) * X + C ((s : ℂ) - 1)))

/- The iterated derivative has the unique root `(1 - s) / (s + 1)`. -/
#check (Polynomial.sharpnessPolynomial_derivative_rootSet : ∀ s : ℕ, 0 < s →
  (derivative^[s] (Polynomial.sharpnessPolynomial s)).rootSet ℂ =
    {((1 : ℂ) - (s : ℂ)) / ((s : ℂ) + 1)})

/- The directed root-set distance attains `2 * s / (s + 1)`. -/
#check (Polynomial.sharpnessPolynomial_excess : ∀ s : ℕ, 0 < s →
  Metric.excess ((Polynomial.sharpnessPolynomial s).rootSet ℂ)
    ((derivative^[s] (Polynomial.sharpnessPolynomial s)).rootSet ℂ) =
      2 * (s : ℝ) / ((s : ℝ) + 1))

/- At derivative order `1`, the derivative of the example has root set `{0}`. -/
#check (Polynomial.sharpnessPolynomial_derivative_rootSet_one :
  (derivative (Polynomial.sharpnessPolynomial 1)).rootSet ℂ = {0})

/- At derivative order `1`, the explicit example attains directed distance `1`. -/
#check (Polynomial.sharpnessPolynomial_excess_one :
  Metric.excess ((Polynomial.sharpnessPolynomial 1).rootSet ℂ)
    ((derivative (Polynomial.sharpnessPolynomial 1)).rootSet ℂ) = 1)

/- Any bound uniform over all degrees greater than `s` is at least `2 * s / (s + 1)`. -/
#check (Polynomial.sharpnessConstant_le : ∀ s : ℕ, 0 < s → ∀ c : ℝ,
  (∀ p : ℂ[X], s < p.natDegree →
    p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 →
    Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) ≤ c) →
      2 * (s : ℝ) / ((s : ℝ) + 1) ≤ c)
