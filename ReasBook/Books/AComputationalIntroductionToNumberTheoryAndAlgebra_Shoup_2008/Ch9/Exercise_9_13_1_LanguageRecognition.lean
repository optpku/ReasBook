/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_5_LasVegas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_2_AtlanticCity

/-!
# Expected-time language recognition packages for §9.7.3

This module owns the reusable `Prop`-valued packages "`L` is recognized by an expected
polynomial-time Las Vegas / Monte Carlo algorithm" of §9.7.3. The source's recognition notions
combine a time bound with an error-conditioned acceptance law: a Las Vegas algorithm computes the
characteristic function of `L` correctly on all inputs, and a Monte Carlo algorithm accepts each
`x ∈ L` with probability at least a constant `δ > 0` and accepts no `x ∉ L`. The existing
predicates `LasVegasRecognizes` and `MonteCarloRecognizesWithError` carry the acceptance laws but
no time bound, so these packages conjoin them with `RunsInExpectedPolynomialTime`.

The two-sided (Atlantic City) expected-time package with `ε < 1/2` is the existing
`RecognizesWithErrorBound` of `Ch9.Exercise_9_13_2_AtlanticCity`.

Everything is `Prop`-valued over the existing bundled carrier `ProbabilisticAlgorithm.Algorithm`;
only the `Prop`-valued laws are deferred. -/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe u v

namespace ProbabilisticAlgorithm

namespace Algorithm

variable {X : Type u}

/-- §9.7.3: `L` is recognized by a Las Vegas algorithm running in expected polynomial time: `A`
runs in expected polynomial time and computes the characteristic function of `L` correctly on all
inputs, i.e. `A.LasVegasRecognizes L`. -/
def LasVegasRecognizesWithTime (A : Algorithm X) (L : Set X) (size : X → ℕ) : Prop :=
  A.RunsInExpectedPolynomialTime size ∧ A.LasVegasRecognizes L

/-- §9.7.3: `L` is recognized by a Monte Carlo algorithm running in expected polynomial time: `A`
runs in expected polynomial time and recognizes `L` with one-sided error `δ > 0`, i.e.
`A.MonteCarloRecognizesWithError L δ`. -/
def MonteCarloRecognizesWithTime (A : Algorithm X) (L : Set X) (δ : ℝ≥0∞)
    (size : X → ℕ) : Prop :=
  A.RunsInExpectedPolynomialTime size ∧ A.MonteCarloRecognizesWithError L δ

/-- Specification of `LasVegasRecognizesWithTime`: `A` recognizes `L` in expected-time Las Vegas
fashion exactly when it runs in expected polynomial time, accepts every `x ∈ L` with probability
`1`, and accepts every `x ∉ L` with probability `0`. -/
theorem lasVegasRecognizesWithTime_spec {A : Algorithm X} {L : Set X} {size : X → ℕ} :
    A.LasVegasRecognizesWithTime L size ↔
      A.RunsInExpectedPolynomialTime size ∧
        (∀ x ∈ L, A.acceptProbability x = 1) ∧ ∀ x ∉ L, A.acceptProbability x = 0 :=
  sorry

/-- Specification of `MonteCarloRecognizesWithTime`: `A` recognizes `L` in expected-time Monte
Carlo fashion with bound `δ` exactly when it runs in expected polynomial time, `0 < δ`, every
`x ∈ L` is accepted with probability at least `δ`, and every `x ∉ L` is accepted with probability
`0`. -/
theorem monteCarloRecognizesWithTime_spec {A : Algorithm X} {L : Set X} {δ : ℝ≥0∞}
    {size : X → ℕ} :
    A.MonteCarloRecognizesWithTime L δ size ↔
      A.RunsInExpectedPolynomialTime size ∧ 0 < δ ∧
        (∀ x ∈ L, δ ≤ A.acceptProbability x) ∧ ∀ x ∉ L, A.acceptProbability x = 0 :=
  sorry

/-- A Las Vegas recognizer that runs in expected polynomial time is an expected-time Las Vegas
recognizer in the packaged sense. -/
theorem lasVegasStrictImpliesDependent {A : Algorithm X} {L : Set X} {size : X → ℕ}
    (h : A.LasVegasRecognizes L) (htime : A.RunsInExpectedPolynomialTime size) :
    A.LasVegasRecognizesWithTime L size :=
  sorry

/-- A Monte Carlo recognizer with one-sided error `δ` that runs in expected polynomial time is an
expected-time Monte Carlo recognizer with bound `δ` in the packaged sense. -/
theorem monteCarloStrictImpliesDependent {A : Algorithm X} {L : Set X} {δ : ℝ≥0∞}
    {size : X → ℕ} (h : A.MonteCarloRecognizesWithError L δ)
    (htime : A.RunsInExpectedPolynomialTime size) :
    A.MonteCarloRecognizesWithTime L δ size :=
  sorry

end Algorithm

end ProbabilisticAlgorithm

end
