/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_11_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.PMFExpectation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_12_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_12_3_ProbabilityLaw

/-!
# Example 8.12.1: an inverse-cube law with finite mean and infinite second moment

Let `X` be distributed as in Example 8.11.3, so that `P(X = k) = 1 / (c * k ^ 3)` for `k : ℕ+` with
`c := ∑' k, 1 / (k : ℝ) ^ 3`. Since `∑_{k ≥ 1} 1 / k ^ 2` converges while `∑_{k ≥ 1} 1 / k`
diverges, the expectation `E[X]` is finite, whereas `E[X ^ 2] = ∞`. Moreover the random variable
`(-1) ^ X * X ^ 2` has no expectation: both of its extended parts have infinite expectation.

Clause (1) only needs the finite-expectation owner `PMF.HasFiniteExpectation` of Definition 8.12.1.
Clauses (2)–(4) use the extended-expectation owners `PMF.positiveIntegral`,
`PMF.negativeIntegral` and `PMF.ExistsExpectation` of Definition 8.12.2. Those owners require a
`MeasurableSpace ℕ+`; the canonical subtype instance comes from
`Ch8.Exercise_8_12_3_ProbabilityLaw`, so these declarations use ordinary typeclass inference.
-/

open Ch8.Example_8_11_3

open ProbabilityTheory.PMF

@[expose] public section

namespace PMF

/-- The source random variable `X` of Example 8.12.1: the identity on the positive integers
`ℕ+`, read as a real-valued random variable. -/
noncomputable abbrev cubeMassRandomVar : ℕ+ → ℝ :=
  fun k ↦ (k : ℝ)

/-- Example 8.12.1 (1). For the inverse-cube law `CubeLaw`, the identity random variable `X` has
finite expectation `E[X] = (1 / c) * ∑_{k ≥ 1} 1 / k ^ 2`, which is finite because the `p`-series
at exponent `2` converges. -/
theorem cubeMass_finiteExpectation : HasFiniteExpectation CubeLaw cubeMassRandomVar :=
  sorry

/-- Example 8.12.1 (2). The square `X ^ 2` of the identity random variable on the inverse-cube law
does not have finite expectation: `E[X ^ 2] = (1 / c) * ∑_{k ≥ 1} 1 / k`, and the harmonic series
diverges. -/
theorem cubeMass_square_not_finiteExpectation :
    ¬ HasFiniteExpectation CubeLaw (fun k : ℕ+ ↦ (k : ℝ) ^ 2) :=
  sorry

/-- Example 8.12.1 (3). The extended expectation of `X ^ 2` for the inverse-cube law is `+∞`: the
nonnegative `positiveIntegral` of the square is `⊤`. -/
theorem cubeMass_square_positiveIntegral_eq_top :
    positiveIntegral CubeLaw (fun k : ℕ+ ↦ (k : ℝ) ^ 2) = ⊤ :=
  sorry

/-- Example 8.12.1 (4). The random variable `(-1) ^ X * X ^ 2` has no expectation for the
inverse-cube law: its positive and negative parts are both infinite. -/
theorem cubeMass_alternatingSquare_not_existsExpectation :
    ¬ ExistsExpectation CubeLaw
      (fun k : ℕ+ ↦ (-1 : ℝ) ^ (k : ℕ) * (k : ℝ) ^ 2) :=
  sorry

end PMF
