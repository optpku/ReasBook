/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_4_1_Uniform
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Example 8.4.1: expectation and variance of the uniform law on `{1, …, m}`

Source numbering: Example 8.29 (orchestrator label `Example 8.4.1`). Let `X` be uniformly
distributed over `{1, …, m}`. Writing `X` as `FinUniform.value m : Fin m → ℝ`,
`k ↦ (k : ℝ) + 1`, against the finite uniform law `FinUniform.distribution m ne`
(the canonical `PMF.uniformOfFintype (Fin m)`, with uniform mass `1/m`), the source computes
`E[X] = ∑_{s = 1}^{m} s · (1/m) = (m + 1)/2`,
`E[X²] = ∑_{s = 1}^{m} s² · (1/m) = (m + 1)(2m + 1)/6`, and
`Var[X] = E[X²] − E[X]² = (m² − 1)/12`.

Expectation is the chapter's finite owner `PMF.expectation` from `Definition 8.4.1`, and `Var` is
the generic measure-level `ProbabilityTheory.variance` of a real random variable applied to
`(FinUniform.distribution m ne).toMeasure`, where `ne : Nonempty (Fin m)` comes from
`FinUniform.nonempty_of_one_le m hm`. The source range `{1, …, m}` is assumed nonempty, and
`1 ≤ m` expresses that.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

@[expose] public section

namespace FinUniform

/-- Example 8.4.1 (1): for `X` uniform over `{1, …, m}`, the displayed weighted sum equals
`∑_{s = 1}^{m} s · (1/m) = m(m + 1)/2 · (1/m) = (m + 1)/2`, the value of `E[X]`.
(source numbering: Example 8.29) -/
theorem expectation_value_sum (m : ℕ) (hm : 1 ≤ m) :
    (∑ s ∈ Finset.range m, ((s : ℝ) + 1) * (m : ℝ)⁻¹) = ((m : ℝ) + 1) / 2 := sorry

/-- Example 8.4.1 (1): for `X` uniform over `{1, …, m}`, `E[X] = (m + 1)/2`, where `E` is
`PMF.expectation` under the uniform law. (source numbering: Example 8.29) -/
theorem expectation_value (m : ℕ) (hm : 1 ≤ m) :
    @PMF.expectation _ _ (@distribution m (nonempty_of_one_le m hm)) (value m) =
      ((m : ℝ) + 1) / 2 :=
  sorry

/-- Example 8.4.1 (2): for `X` uniform over `{1, …, m}`, the displayed weighted sum equals
`∑_{s = 1}^{m} s² · (1/m) = m(m + 1)(2m + 1)/6 · (1/m) = (m + 1)(2m + 1)/6`,
the value of `E[X²]`. (source numbering: Example 8.29) -/
theorem expectation_sq_value_sum (m : ℕ) (hm : 1 ≤ m) :
    (∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ 2 * (m : ℝ)⁻¹) =
      ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := sorry

/-- Example 8.4.1 (2): for `X` uniform over `{1, …, m}`, `E[X²] = (m + 1)(2m + 1)/6`, where `E`
is `PMF.expectation` under the uniform law. (source numbering: Example 8.29) -/
theorem expectation_sq_value (m : ℕ) (hm : 1 ≤ m) :
    @PMF.expectation _ _ (@distribution m (nonempty_of_one_le m hm)) (fun k ↦ (value m k) ^ 2) =
      ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := sorry

/-- Example 8.4.1 (3): for `X` uniform over `{1, …, m}`,
`Var[X] = E[X²] − E[X]² = (m² − 1)/12`, with `Var` the `ProbabilityTheory.variance` of `X`
under the uniform measure. (source numbering: Example 8.29) -/
theorem variance_value (m : ℕ) (hm : 1 ≤ m) :
    variance (value m) (@distribution m (nonempty_of_one_le m hm)).toMeasure =
      ((m : ℝ) ^ 2 - 1) / 12 := sorry

end FinUniform
