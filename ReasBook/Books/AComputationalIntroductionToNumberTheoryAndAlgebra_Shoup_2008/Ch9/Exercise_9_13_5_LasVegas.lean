/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_3_MonteCarlo
public import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Las Vegas recognition and deterministic polynomial time (§9.7.3)

This module owns the reusable primitives for the zero-sided flavor of §9.7.3: a Las Vegas
recognizer of `L` is an algorithm that computes the characteristic function of `L` correctly on
all inputs `x` (zero-sided error), so it accepts `x` with probability `1` if `x ∈ L` and with
probability `0` otherwise. A deterministic polynomial-time recognizer is an algorithm whose
sample space on every input is a single execution, so there is nothing to randomize, and whose
running time obeys a strict polynomial bound.

The predicates are `Prop`-valued facts about the existing bundled carrier
`ProbabilisticAlgorithm.Algorithm`; only the `Prop`-valued laws are deferred. -/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe u v

namespace ProbabilisticAlgorithm

namespace Algorithm

variable {X : Type u}

/-- §9.7.3: `A` is a Las Vegas recognizer of `L` if it computes the characteristic function of
`L` correctly on all inputs, i.e. for every `x` the acceptance probability of `A` on `x` is exactly
`1` when `x ∈ L` and exactly `0` otherwise. This is the source's zero-sided error notion; it is
equivalently the statement that the (one-point) law of the output is the point mass at the correct
bit. -/
def LasVegasRecognizes (A : Algorithm X) (L : Set X) : Prop :=
  ∀ x : X, A.acceptProbability x = 1 ↔ x ∈ L

/-- `A` is deterministic: on every input `x` the law `A.outputLaw x` of the output is a point
mass on `Bool`, i.e. the output bit is determined by the input and does not depend on the
randomness of the execution. This is the source's requirement that a deterministic recognizer
has no underlying randomness: "which bit is output" is a function of `x` alone. Note that a
constant running time alone would not suffice, since an algorithm may ignore its randomness for
the time but not for the output. -/
def IsDeterministic (A : Algorithm X) : Prop :=
  ∀ x : X, ∃ b : Bool, A.outputLaw x = MeasureTheory.Measure.dirac b

/-- `A` runs in deterministic polynomial time: `A` is deterministic (`A.IsDeterministic`, so the
output is a function of the input alone), runs in strict polynomial time (the source's
`a·n^b + c` bound on every execution), and its running time does not depend on the execution:
every two executions on the same input `x` halt after the same number of steps. -/
def RunsInDeterministicPolynomialTime (A : Algorithm X) (size : X → ℕ) : Prop :=
  A.IsDeterministic ∧ A.RunsInStrictPolynomialTime size ∧
    ∀ x : X, ∀ ω ω' : A.Ω x, A.time x ω = A.time x ω'

/-- `L` is recognized in deterministic polynomial time: there is a deterministic algorithm `B`
whose running time is a function of the input alone, bounded by a strict polynomial bound in
`size`, and which accepts exactly the inputs in `L`. This is the source's conclusion "`L` may be
recognized in deterministic polynomial time". -/
def DeterministicallyRecognizes (L : Set X) (size : X → ℕ) : Prop :=
  ∃ B : Algorithm.{u, v} X,
    B.RunsInDeterministicPolynomialTime size ∧ ∀ x : X, B.acceptProbability x = 1 ↔ x ∈ L

/-- Specification of `LasVegasRecognizes`: `A` is a Las Vegas recognizer of `L` exactly when the
acceptance probability of `A` on `x` is `1` for `x ∈ L` and `0` for `x ∉ L`. -/
theorem lasVegasRecognizes_spec {A : Algorithm X} {L : Set X} :
    A.LasVegasRecognizes L ↔
      (∀ x ∈ L, A.acceptProbability x = 1) ∧ ∀ x ∉ L, A.acceptProbability x = 0 :=
  sorry

/-- On a member of `L`, a Las Vegas recognizer accepts with probability exactly `1`. -/
theorem lasVegas_acceptProbability_eq_one {A : Algorithm X} {L : Set X}
    (hLV : A.LasVegasRecognizes L) {x : X} (hx : x ∈ L) : A.acceptProbability x = 1 :=
  sorry

/-- Outside `L`, a Las Vegas recognizer accepts with probability exactly `0`. -/
theorem lasVegas_acceptProbability_eq_zero {A : Algorithm X} {L : Set X}
    (hLV : A.LasVegasRecognizes L) {x : X} (hx : x ∉ L) : A.acceptProbability x = 0 :=
  sorry

/-- Monotonicity form of the zero-sided condition: a Las Vegas recognizer of `L` also works as a
Las Vegas recognizer of any set with the same characteristic function, i.e. of any `L'` such that
`x ∈ L ↔ x ∈ L'` for all `x`. -/
theorem lasVegasRecognizes_congr {A : Algorithm X} {L L' : Set X}
    (hLV : A.LasVegasRecognizes L) (h : ∀ x : X, (x ∈ L ↔ x ∈ L')) :
    A.LasVegasRecognizes L' :=
  sorry

/-- A deterministic polynomial-time algorithm in particular runs in strict polynomial time. -/
theorem runsInDeterministicPolynomialTime_strict {A : Algorithm X} {size : X → ℕ}
    (h : A.RunsInDeterministicPolynomialTime size) : A.RunsInStrictPolynomialTime size :=
  sorry

/-- A deterministic polynomial-time algorithm in particular is deterministic. -/
theorem isDeterministic_of_runsInDeterministicPolynomialTime {A : Algorithm X} {size : X → ℕ}
    (h : A.RunsInDeterministicPolynomialTime size) : A.IsDeterministic :=
  sorry

/-- A deterministic algorithm accepts soundly: on every input its acceptance probability is
either `1` (the deterministic output bit is `true`) or `0` (it is `false`). In particular it never
accepts an input whose deterministic output is `false`, so a deterministic recognizer recognizes
exactly the inputs with deterministic output `true`. -/
theorem isDeterministic_acceptProbability {A : Algorithm X} (hdet : A.IsDeterministic) (x : X) :
    A.acceptProbability x = 1 ∨ A.acceptProbability x = 0 :=
  sorry

/-- Specification of `DeterministicallyRecognizes`: `L` is recognized in deterministic
polynomial time exactly when there is a deterministic algorithm `B` with strict polynomial time on
every execution, execution-independent running time, and acceptance probability `1` on exactly
the members of `L`. -/
theorem deterministicallyRecognizes_spec {L : Set X} {size : X → ℕ} :
    DeterministicallyRecognizes L size ↔
      ∃ B : Algorithm.{u, v} X,
        B.IsDeterministic ∧ B.RunsInStrictPolynomialTime size ∧
          (∀ x : X, ∀ ω ω' : B.Ω x, B.time x ω = B.time x ω') ∧
            ∀ x : X, B.acceptProbability x = 1 ↔ x ∈ L :=
  sorry

end Algorithm

end ProbabilisticAlgorithm

end
