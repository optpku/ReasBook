/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_3_MonteCarlo
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Definition 9.2.8: expected polynomial time

The source says that an algorithm `A` runs in expected polynomial time if there are constants
`a`, `b`, and `c` such that for every `n` and every input `x` of size `n`, the expected running
time of `A` on input `x` is at most `a * n ^ b + c`. The expected running time may be infinite,
and the input `x` is fixed (not sampled), so only the algorithm's own execution distribution is
integrated over.

The canonical owner of this notion in the repository is
`ProbabilisticAlgorithm.Algorithm.RunsInExpectedPolynomialTime`, which bounds the expected
running time `Algorithm.expectedTime A x = ∫⁻ ω, (A.time x ω : ℝ≥0∞) ∂(A.P x)`, an `ℝ≥0∞` value,
by `a * (size x) ^ b + c` for every input `x`. The labelled entry below is the check-only
identification of that owner. The companion statements expose its defining content and the
bridge to the per-size reading of the source, where the size of `x` is carried by an explicit
size function `size : X → ℕ`.

This is distinct from `Algorithm.RunsInStrictPolynomialTime` (Definition 9.2.9), which bounds
every execution rather than the expectation.
-/

open ProbabilisticAlgorithm
open scoped ENNReal

@[expose] public section

universe u v

/-
Definition 9.2.8: an algorithm `A` runs in expected polynomial time (with respect to the
input-size function `size`) exactly when it satisfies the canonical predicate
`Algorithm.RunsInExpectedPolynomialTime`, whose expectation is `Algorithm.expectedTime`.
-/
#check @Algorithm.RunsInExpectedPolynomialTime
#check @Algorithm.expectedTime

namespace Algorithm

/-- Definition 9.2.8 (1): the repository-owner form of expected polynomial time, with the explicit
constants `a`, `b`, `c` bounding the expected running time `A.expectedTime x` for every input `x`
by `a * (size x) ^ b + c`; infinite expected running time is allowed. -/
theorem runsInExpectedPolynomialTime_iff {X : Type u} (A : Algorithm X) (size : X → ℕ) :
    A.RunsInExpectedPolynomialTime size ↔
      ∃ a b c : ℕ, ∀ x : X, A.expectedTime x ≤ (a : ℝ≥0∞) * (size x : ℝ≥0∞) ^ b + c :=
  sorry

/-- Definition 9.2.8 (2): the source's per-size reading, where on every input `x` of size
`n = size x` the expected running time is at most `a * n ^ b + c`. -/
theorem runsInExpectedPolynomialTime_iff_forall_size {X : Type u} (A : Algorithm X)
    (size : X → ℕ) :
    A.RunsInExpectedPolynomialTime size ↔
      ∃ a b c : ℕ, ∀ n : ℕ, ∀ x : X, size x = n →
        A.expectedTime x ≤ (a : ℝ≥0∞) * (n : ℝ≥0∞) ^ b + c :=
  sorry

/-- Definition 9.2.8 (3): the witnesses `a`, `b`, `c` of expected polynomial time bound the
expected running time of every input by `a * (size x) ^ b + c`. -/
theorem exists_bounds_of_runsInExpectedPolynomialTime {X : Type u} (A : Algorithm X)
    (size : X → ℕ) (h : A.RunsInExpectedPolynomialTime size) :
    ∃ a b c : ℕ, ∀ x : X, A.expectedTime x ≤ (a : ℝ≥0∞) * (size x : ℝ≥0∞) ^ b + c :=
  sorry

end Algorithm

end


@[expose] public section
namespace ANTLocal.RandomIntRAM

/-- Expected polynomial time uses actual accumulated instruction costs and
almost-sure completion for each binary-serialized input. -/
def SourceExpectedPolynomialTime (program : Program) : Prop :=
  NoOracle program ∧ ∃ a b c : ℕ, ∀ input : List ℤ,
    (⨆ fuel, doneProbability program noOracles input fuel) = 1 ∧
    expectedTime program noOracles input ≤
      (a : ℝ≥0∞) * (IntRAM.serialize input).length ^ b + c

end ANTLocal.RandomIntRAM
