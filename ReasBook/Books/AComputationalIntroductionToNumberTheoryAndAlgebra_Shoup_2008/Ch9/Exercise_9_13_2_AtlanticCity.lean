/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_3_MonteCarlo

/-!
# Two-sided recognition packages for Atlantic City algorithms (§9.7.2)

This module owns the two-sided analogues of the Monte Carlo recognition packages of
`Ch9.Exercise_9_13_3_MonteCarlo`. An Atlantic City recognizer of `L` runs in expected polynomial
time and recognizes `L` with two-sided error `ε < 1/2`; the amplified recognizer of Exercise 9.15
runs in strict polynomial time and its error probability is at most `2^{-n}` on inputs of size
`n`.

The predicates are `Prop`-valued facts on the existing bundled carrier
`ProbabilisticAlgorithm.Algorithm`; the per-input sample spaces, execution measures, outputs, and
running times are the carrier's explicit data. Only the time, error, and recognition laws are
deferred.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe u v

namespace ProbabilisticAlgorithm

namespace Algorithm

variable {X : Type u}

/-- §9.7.3: `L` is recognized by an Atlantic City algorithm running in expected polynomial time:
there is an algorithm `B` running in expected polynomial time and a constant two-sided error
`ε < 1/2` with `1 - ε ≤ B.acceptProbability x` on `x ∈ L` and `B.acceptProbability x ≤ ε` on
`x ∉ L`. This packages the expected-time Atlantic City recognition notion of source Exercise
9.14 (label Exercise 9.13.1), whereas `RecognizedWithStrictPolyTimeErrorBound` below is the
Exercise 9.15 conclusion. -/
def RecognizesWithErrorBound (L : Set X) (size : X → ℕ) : Prop :=
  ∃ B : Algorithm.{u, v} X, ∃ ε : ℝ≥0∞, ε < 1 / 2 ∧
    B.RunsInExpectedPolynomialTime size ∧ B.RecognizesWithError L ε

/-- Exercise 9.15: `L` is recognized by an Atlantic City algorithm running in strict polynomial
time whose error probability is at most `2^{-n}` on inputs `x` of size `size x = n`: there is an
algorithm `B`, a two-sided error `ε < 1/2`, a strict polynomial bound on every execution, and
`B.acceptProbability x ≤ (2 : ℝ≥0∞) ^ (-((size x : ℕ) : ℤ))` for every input `x`. -/
def RecognizedWithStrictPolyTimeErrorBound (L : Set X) (size : X → ℕ) : Prop :=
  ∃ B : Algorithm.{u, v} X, ∃ ε : ℝ≥0∞, ε < 1 / 2 ∧
    B.RunsInStrictPolynomialTime size ∧ B.RecognizesWithError L ε ∧
      ∀ x : X, B.acceptProbability x ≤ (2 : ℝ≥0∞) ^ (-((size x : ℕ) : ℤ))

/-- `RecognizesWithErrorBound L size` unfolds to the existential expected-time two-sided
recognizer together with its error constant and both recognition inequalities. -/
theorem recognizesWithErrorBound_spec {L : Set X} {size : X → ℕ} :
    RecognizesWithErrorBound L size ↔
      ∃ B : Algorithm.{u, v} X, ∃ ε : ℝ≥0∞, ε < 1 / 2 ∧
        B.RunsInExpectedPolynomialTime size ∧ B.RecognizesWithError L ε :=
  sorry

/-- `RecognizedWithStrictPolyTimeErrorBound L size` unfolds to the existential strict-time
two-sided recognizer together with `ε < 1/2`, the strict polynomial bound, and the per-input
exponential error bound. -/
theorem recognizedWithStrictPolyTimeErrorBound_spec {L : Set X} {size : X → ℕ} :
    RecognizedWithStrictPolyTimeErrorBound L size ↔
      ∃ B : Algorithm.{u, v} X, ∃ ε : ℝ≥0∞, ε < 1 / 2 ∧
        B.RunsInStrictPolynomialTime size ∧ B.RecognizesWithError L ε ∧
          ∀ x : X, B.acceptProbability x ≤ (2 : ℝ≥0∞) ^ (-((size x : ℕ) : ℤ)) :=
  sorry

/-- Direct projection of the exponential error bound from
`RecognizedWithStrictPolyTimeErrorBound`: the witness algorithm accepts every input `x` with
probability at most `(2 : ℝ≥0∞) ^ (-((size x : ℕ) : ℤ))`. -/
theorem strictPolyTimeError_le {L : Set X} {size : X → ℕ}
    (h : RecognizedWithStrictPolyTimeErrorBound L size) :
    ∃ B : Algorithm.{u, v} X, ∃ ε : ℝ≥0∞, ε < 1 / 2 ∧
      B.RunsInStrictPolynomialTime size ∧ B.RecognizesWithError L ε ∧
        ∀ x : X, B.acceptProbability x ≤ (2 : ℝ≥0∞) ^ (-((size x : ℕ) : ℤ)) :=
  sorry

/-- `RecognizesWithErrorBound` is invariant under extensionally equal languages: if
`x ∈ L ↔ x ∈ L'` for every input, then a two-sided expected-time recognizer of `L` is one of
`L'`. -/
theorem recognizesWithErrorBound_mono {L L' : Set X} {size : X → ℕ}
    (hLL' : ∀ x : X, x ∈ L ↔ x ∈ L')
    (h : RecognizesWithErrorBound L size) :
    RecognizesWithErrorBound L' size :=
  sorry

end Algorithm

end ProbabilisticAlgorithm

end
