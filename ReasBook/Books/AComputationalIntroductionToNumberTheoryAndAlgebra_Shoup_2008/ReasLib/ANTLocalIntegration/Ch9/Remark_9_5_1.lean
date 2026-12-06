/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_1

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Assumption_9_5_1_ProbabilisticPrimality
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_5_1_Probability

/-!
# Remark 9.5.1: one-sided error of the probabilistic primality test

While the §9.4.1 analysis assumed an efficient deterministic `IsPrime`, there are simpler and far
more efficient probabilistic primality tests; the test discussed in the next chapter has
one-sided error: a prime input is always accepted, and a composite input is accepted with
probability at most `ε`. The source's remark that `ε` may be tuned small (e.g. `2⁻¹⁰⁰`) is
descriptive motivation, not a mathematical assertion about a given test. The formal statement is
recorded as canonical reuse of the bundled owner `ProbabilisticPrimalityTest` of Assumption 9.5.1,
with the reusable algorithm-level predicate `Algorithm.OneSidedPrimalityTest` in
`Ch9.Remark_9_5_1_Probability`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe u

/- Remark 9.5.1: in the §9.4.1 analysis `IsPrime` was assumed efficient and deterministic.
Probabilistic primality tests are simpler and far more efficient, and the test discussed in the
next chapter has one-sided error: a prime input `n` is always accepted (`true`), while a composite
input `n` may be accepted or rejected, with acceptance probability at most `ε`, a very small number
(the test may be tuned to make `ε` quite small, e.g. `2⁻¹⁰⁰`).

The remark introduces no new mathematical operation, so the statement is recorded as canonical
reuse of the bundled owner `ProbabilisticPrimalityTest` of Assumption 9.5.1 and its atomic
projections, together with the per-input predicate `Algorithm.OneSidedPrimalityTest`. -/
#check @ProbabilisticPrimalityTest
#check @ProbabilisticPrimalityTest.acceptsPrime
#check @ProbabilisticPrimalityTest.errorBounded
#check @ProbabilisticAlgorithm.Algorithm.OneSidedPrimalityTest
#check @ProbabilisticAlgorithm.Algorithm.OneSidedPrimalityTest.acceptProbability_le_of_not_prime

end

@[expose] public section
namespace AntStatements.Ch9

/-- The next chapter's one-sided test, repeated fifty times, has at most the
source's example false-positive probability 2^-100. -/
theorem mr_fifty_round_composite_bound (n : ℕ) (hn : 1 < n) (hcomp : ¬ n.Prime) :
    ANTLocal.Primality.acceptance n 50 ≤ (2 : ℝ)^(-(100 : ℤ)) := by sorry

end AntStatements.Ch9
