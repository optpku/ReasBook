/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Monte Carlo language recognition and polynomial bounds (§9.7)

This module owns the reusable primitives for the "language recognition" flavor of §9.7.3 and the
strict-polynomial-time reduction of §9.7.2: a probabilistic algorithm that, on each input `x`,
has an execution distribution `P x` on a sample space `Ω x`, a Boolean `output`, and a running
time `time`; the running-time predicates "runs in expected polynomial time" and "runs in strict
polynomial time"; and the source's Monte Carlo recognition with one-sided error.

The source fixes an input size `size x` (the number of memory cells used to represent `x`, §3.2)
and states the polynomial bounds over inputs of size `n`. Following §9.7.3, a Monte Carlo
algorithm for a language `L` accepts every `x ∈ L` with probability bounded below by a constant
`δ > 0` and accepts no `x ∉ L` (probability `0`); the strict-polynomial-time error probability is
bounded by `2^{-n}` on inputs of size `n`.

The concrete data — the sample spaces, execution measures, output, running-time, and stage
random variables — is explicit; only the `Prop`-valued time, error, and recognition laws are
deferred.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe u v

namespace ProbabilisticAlgorithm

/-- A probabilistic algorithm decided on a fixed input type `X`, as used for language recognition
in §9.7.3: for each input `x` an execution sample space `Ω x` with a probability measure `P x`,
together with the Boolean `output` and the number of steps `time` of that execution. The
per-input sample spaces are the source's "distribution associated with `A` on input `x`"; the
running time is measured in steps, so that "at most `a·n^b + c`" is a `ℕ`-valued bound. This is
the reusable owner of the probabilistic algorithm itself; the time, error, and recognition
predicates on it live in this module. -/
structure Algorithm (X : Type u) where
  /-- The execution sample space `Ω x` of the algorithm on input `x`. -/
  Ω : X → Type v
  /-- The measurable structure on each per-input sample space. -/
  [measurableSpaceΩ : ∀ x, MeasurableSpace (Ω x)]
  /-- The execution probability measure `P x` associated with the algorithm on input `x`. -/
  P : ∀ x, Measure (Ω x)
  /-- Each execution measure `P x` is a probability measure. -/
  prob : ∀ x, IsProbabilityMeasure (P x)
  /-- The output of an execution: on input `x` and path `ω`, `output x ω ∈ {0, 1}`. -/
  output : ∀ x, Ω x → Bool
  /-- The running time of an execution, in steps. -/
  time : ∀ x, Ω x → ℕ

attribute [instance] Algorithm.measurableSpaceΩ Algorithm.prob


namespace Algorithm

variable {X : Type u}

/-- The probability content of the output: `P[A(x) outputs 1]`, the `P x`-measure of the event
that the execution outputs `1` (`true`). This is the object the source bounds in its Monte Carlo
acceptance conditions. -/
noncomputable def acceptProbability (A : Algorithm X) (x : X) : ℝ≥0∞ :=
  A.P x {ω | A.output x ω = true}

/-- The pushforward law of the output on input `x`: the law of `A(x)`'s Boolean result. -/
noncomputable def outputLaw (A : Algorithm X) (x : X) : Measure Bool :=
  Measure.map (A.output x) (A.P x)

/-- The expected running time on input `x`, `E[Z] = ∫⁻ ω, time x ω ∂(P x)`, as an `ℝ≥0∞`
integral so that infinite expectation is allowed, matching §9.1.2. -/
noncomputable def expectedTime (A : Algorithm X) (x : X) : ℝ≥0∞ :=
  ∫⁻ ω, (A.time x ω : ℝ≥0∞) ∂A.P x

/-- §9.1: `A` runs in expected polynomial time if there are constants `a`, `b`, `c` such that for
every input `x` of size `n` the expected running time is at most `a·n^b + c`. The size function
`size : X → ℕ` is explicit, as the source bounds over inputs of a fixed size. -/
def RunsInExpectedPolynomialTime (A : Algorithm X) (size : X → ℕ) : Prop :=
  ∃ a b c : ℕ, ∀ x : X, A.expectedTime x ≤ (a : ℝ≥0∞) * (size x : ℝ≥0∞) ^ b + c

/-- §9.1: `A` runs in strict polynomial time if there are constants `a`, `b`, `c` such that on
every input `x` of size `n` *every* execution halts within `a·n^b + c` steps — the running-time
random variable `time x` is bounded by `a·n^b + c` on the whole sample space, not merely in
expectation. -/
def RunsInStrictPolynomialTime (A : Algorithm X) (size : X → ℕ) : Prop :=
  ∃ a b c : ℕ, ∀ x : X, ∀ ω : A.Ω x, A.time x ω ≤ a * size x ^ b + c

/-- §9.7.3: `A` recognizes `L` with Monte Carlo one-sided error `δ > 0`: every `x ∈ L` is
accepted with probability at least `δ`, and no `x ∉ L` is ever accepted (`P[A(x) outputs 1] = 0`).
This is the source's Monte Carlo acceptance condition, with the constant `δ` explicit. -/
def MonteCarloRecognizesWithError (A : Algorithm X) (L : Set X) (δ : ℝ≥0∞) : Prop :=
  0 < δ ∧ (∀ x ∈ L, δ ≤ A.acceptProbability x) ∧ (∀ x ∉ L, A.acceptProbability x = 0)

/-- §9.7.3: `A` is an (Atlantic-City-style) two-sided recognizer of `L` with error probability
`ε`: on every `x ∈ L` the acceptance probability is at least `1 - ε` (completeness), and on every
`x ∉ L` it is at most `ε` (soundness). This is the source's two-sided error notion, recorded
without a decidable-membership assumption on `L`. -/
def RecognizesWithError (A : Algorithm X) (L : Set X) (ε : ℝ≥0∞) : Prop :=
  (∀ x ∈ L, 1 - ε ≤ A.acceptProbability x) ∧ (∀ x ∉ L, A.acceptProbability x ≤ ε)

/-- §9.7.3: the constant `δ > 0` is a valid Monte Carlo acceptance lower bound for `A` on `L`. -/
def HasMonteCarloAcceptanceBound (A : Algorithm X) (L : Set X) (δ : ℝ≥0∞) : Prop :=
  0 < δ ∧ ∀ x ∈ L, δ ≤ A.acceptProbability x

/-- The exponential error bound `2^{-n}` of §9.7.2, at `n = size x`, as the `ℝ≥0∞` power
`(2 : ℝ≥0∞) ^ (-((size x : ℕ) : ℤ))`. -/
noncomputable def expErrorBound (size : X → ℕ) (x : X) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (-((size x : ℕ) : ℤ))

/-- The number of steps of the §9.7.2 cut-off simulation of `A` that runs `A` for at most
`cutoff x` steps: every step is charged `1` unit of time, so the simulation takes
`min (time x ω) (cutoff x)` steps (the cut-off instruction and the `O(1)` output are absorbed
into the constants). -/
def runsWithin (A : Algorithm X) (cutoff : X → ℕ) (x : X) (ω : A.Ω x) : ℕ :=
  min (A.time x ω) (cutoff x)

/-- The cut-off simulation of `A` runs in strict polynomial time if there are `a`, `b`, `c` such
that on every input `x` and every execution `ω` it halts within `a·size x^b + c` steps. -/
def RunsInStrictPolynomialTimeWith (A : Algorithm X) (size : X → ℕ) (cutoff : X → ℕ) : Prop :=
  ∃ a b c : ℕ, ∀ x : X, ∀ ω : A.Ω x, A.runsWithin cutoff x ω ≤ a * size x ^ b + c

/-- The output of the §9.7.2 cut-off simulation of `A`: if `A` halts on `ω` within `cutoff x`
steps the output is `A.output x ω`; otherwise the simulation halts with the source's "arbitrary
output" `false`. -/
noncomputable def cutOffResult (A : Algorithm X) (cutoff : X → ℕ) (x : X) (ω : A.Ω x) : Bool :=
  if A.time x ω ≤ cutoff x then A.output x ω else false

/-- The §9.7.2 cut-off simulation `A'` of `A` as an algorithm in its own right: it runs on the
same execution sample space with the same execution measure, answers `A` when `A` halts within
`cutoff x` steps (`cutOffResult`), and halts with an arbitrary output `false` otherwise, taking
`min (time x ω) (cutoff x)` steps (`runsWithin`). Its output and time are the simulation's own,
so its `acceptProbability` bounds the probability that the simulation accepts, not the acceptance
probability of `A`. -/
noncomputable def cutOffAlgorithm (A : Algorithm X) (cutoff : X → ℕ) : Algorithm X where
  Ω := A.Ω
  measurableSpaceΩ := A.measurableSpaceΩ
  P := A.P
  prob := A.prob
  output x := A.cutOffResult cutoff x
  time x := A.runsWithin cutoff x

/-- The output of the cut-off simulation `A.cutOffAlgorithm cutoff` on input `x` is
`A.cutOffResult cutoff x`. -/
theorem cutOffAlgorithm_output (A : Algorithm X) (cutoff : X → ℕ) (x : X) (ω : A.Ω x) :
    (A.cutOffAlgorithm cutoff).output x ω = A.cutOffResult cutoff x ω :=
  rfl

/-- The running time of the cut-off simulation `A.cutOffAlgorithm cutoff` on input `x` is
`A.runsWithin cutoff x`, i.e. `min (time x ω) (cutoff x)`. -/
theorem cutOffAlgorithm_time (A : Algorithm X) (cutoff : X → ℕ) (x : X) (ω : A.Ω x) :
    (A.cutOffAlgorithm cutoff).time x ω = A.runsWithin cutoff x ω :=
  rfl

/-- The error probability of the cut-off simulation of `A` on input `x`: the probability that
the simulation either is cut off (`time x ω > cutoff x`) or outputs the wrong Boolean. This is
the source's "probability that `A'` errs": the failure to halt within the cut-off together with
the error of the simulation's answer, i.e. a statement about the simulation, not about the
halting mass of `A`. -/
noncomputable def cutOffError (A : Algorithm X) (L : Set X) (x : X) (cutoff : X → ℕ) : ℝ≥0∞ :=
  A.P x {ω : A.Ω x | A.cutOffResult cutoff x ω ≠ (x ∈ L)}

/-- The error of the cut-off simulation `A.cutOffAlgorithm cutoff` on input `x` is the mass of
executions on which the simulation is cut off or answers with the wrong Boolean. -/
theorem cutOffError_eq_agreementError (A : Algorithm X) (L : Set X) (cutoff : X → ℕ) (x : X) :
    A.cutOffError L x cutoff =
      A.P x {ω : A.Ω x | A.cutOffResult cutoff x ω ≠ (x ∈ L)} :=
  rfl

/-- §9.7.3 (Exercise 9.16): `L` is recognized by a Monte Carlo algorithm running in strict
polynomial time whose error probability is at most `2^{-n}` on inputs of size `n`. There is a
Monte Carlo recognizer `A` of `L` running in expected polynomial time and a per-input cut-off
`cutoff x` such that the §9.7.2 cut-off simulation of `A` — which answers `A` when it halts
within `cutoff x` and halts with an arbitrary output otherwise — runs in strict polynomial time
and errs with probability at most `2^{-size x}` on every input. The error is measured over the
executions of the cut-off simulation, so this does not assert that the halting mass of `A` is
small. -/
noncomputable def MonteCarloRecognizesStrictly (L : Set X) (size : X → ℕ) : Prop :=
  ∃ A : Algorithm.{u, v} X, ∃ δ : ℝ≥0∞,
    A.RunsInExpectedPolynomialTime size ∧ A.MonteCarloRecognizesWithError L δ ∧
      ∃ cutoff : X → ℕ,
        A.RunsInStrictPolynomialTimeWith size cutoff ∧
          (∀ x : X, A.cutOffError L x cutoff ≤ expErrorBound size x)

/-- §9.7.3 (Exercise 9.16): `L` is recognized by a Monte Carlo algorithm `B` that runs in strict
polynomial time and errs with probability at most `2^{-size x}` on each input. `B` is a genuine
algorithm with its own sample space, execution measure, output and running time: it has a
positive Monte Carlo acceptance lower bound `δ'`, satisfies `B.RunsInStrictPolynomialTime size`,
and its execution law misses the characteristic function of `L` on `x` with probability at most
`2^{-size x}`. -/
noncomputable def MonteCarloRecognizesWithStrictTimeErrorBound (L : Set X) (size : X → ℕ) : Prop :=
  ∃ B : Algorithm.{u, v} X, ∃ δ' : ℝ≥0∞,
    0 < δ' ∧ B.RunsInStrictPolynomialTime size ∧
      B.MonteCarloRecognizesWithError L δ' ∧
        ∀ x : X, B.P x {ω : B.Ω x | B.output x ω ≠ (x ∈ L)} ≤ expErrorBound size x

/-- `MonteCarloRecognizesWithStrictTimeErrorBound L size` unfolds to a strict-polynomial-time
Monte Carlo recognizer `B` of `L` with positive acceptance bound `δ'` together with its per-input
agreement-error bound against the characteristic function of `L`. -/
theorem monteCarloRecognizesWithStrictTimeErrorBound_spec {L : Set X} {size : X → ℕ} :
    MonteCarloRecognizesWithStrictTimeErrorBound L size ↔
      ∃ B : Algorithm.{u, v} X, ∃ δ' : ℝ≥0∞,
        0 < δ' ∧ B.RunsInStrictPolynomialTime size ∧
          B.MonteCarloRecognizesWithError L δ' ∧
            ∀ x : X, B.P x {ω : B.Ω x | B.output x ω ≠ (x ∈ L)} ≤ expErrorBound size x :=
  sorry

/-- An elimination lemma for `MonteCarloRecognizesWithStrictTimeErrorBound`: an explicit
strict-polynomial-time Monte Carlo recognizer `B` of `L` whose failure mass on every input `x` is
at most `2^{-size x}`. -/
theorem exists_monteCarloRecognizesWithStrictTimeErrorBound {L : Set X} {size : X → ℕ}
    (h : MonteCarloRecognizesWithStrictTimeErrorBound L size) :
    ∃ B : Algorithm.{u, v} X, ∃ δ' : ℝ≥0∞,
      0 < δ' ∧ B.RunsInStrictPolynomialTime size ∧
        B.MonteCarloRecognizesWithError L δ' ∧
          ∀ x : X, B.P x {ω : B.Ω x | B.output x ω ≠ (x ∈ L)} ≤ expErrorBound size x :=
  sorry

/-- The cut-off simulation of a Monte Carlo recognizer is exposed as the witness algorithm of the
strict-time conclusion: if the §9.7.2 simulation `A.cutOffAlgorithm cutoff` of a Monte Carlo
recognizer `A` of `L` runs in strict polynomial time and its failure mass on every input is at
most `2^{-size x}`, then `L` is recognized with strict-time error bound `2^{-size x}` with the
simulation itself as the witnessing algorithm. -/
theorem monteCarloRecognizesWithStrictTimeErrorBound_of_cutOffAlgorithm {L : Set X}
    {size : X → ℕ} {A : Algorithm.{u, v} X} {δ : ℝ≥0∞} {cutoff : X → ℕ}
    (hδ : A.MonteCarloRecognizesWithError L δ)
    (hstrict : (A.cutOffAlgorithm cutoff).RunsInStrictPolynomialTime size)
    (herror : ∀ x : X, A.cutOffError L x cutoff ≤ expErrorBound size x) :
    MonteCarloRecognizesWithStrictTimeErrorBound L size :=
  sorry

/-- The acceptance-probability view of the strict-time Monte Carlo conclusion: there is a
cut-off simulation of a Monte Carlo recognizer `A` of `L` that runs in strict polynomial time and
whose output agrees with the characteristic function of `L` with probability at least
`1 - 2^{-size x}` on every input. The agreement is with the simulation's own output (halting with
an arbitrary output when cut off), not with the acceptance probability of `A`. -/
noncomputable def MonteCarloRecognizedWithErrorBound (L : Set X) (size : X → ℕ) : Prop :=
  ∃ A : Algorithm.{u, v} X, ∃ δ : ℝ≥0∞, ∃ cutoff : X → ℕ,
    0 < δ ∧ A.MonteCarloRecognizesWithError L δ ∧
      A.RunsInStrictPolynomialTimeWith size cutoff ∧
        ∀ x : X, A.P x {ω : A.Ω x | A.cutOffResult cutoff x ω = (x ∈ L)} ≥
          1 - expErrorBound size x

/-- `MonteCarloRecognizesStrictly L size` unfolds to the cut-off simulation of a Monte Carlo
recognizer `A` of `L` that runs in expected polynomial time: its explicit cut-off, the strict
polynomial bound on the cut-off execution, and the per-input error mass
`cutOffError L x cutoff ≤ 2^{-size x}`. -/
theorem monteCarloRecognizesStrictly_spec {L : Set X} {size : X → ℕ} :
    MonteCarloRecognizesStrictly L size ↔
      ∃ A : Algorithm.{u, v} X, ∃ δ : ℝ≥0∞,
        A.RunsInExpectedPolynomialTime size ∧ A.MonteCarloRecognizesWithError L δ ∧
          ∃ cutoff : X → ℕ,
            A.RunsInStrictPolynomialTimeWith size cutoff ∧
              (∀ x : X, A.cutOffError L x cutoff ≤ expErrorBound size x) :=
  sorry

/-- `MonteCarloRecognizedWithErrorBound L size` unfolds to the cut-off simulation of a Monte
Carlo recognizer of `L` that runs in strict polynomial time and agrees with the characteristic
function of `L` on each input with probability at least `1 - 2^{-size x}`. -/
theorem monteCarloRecognizedWithErrorBound_spec {L : Set X} {size : X → ℕ} :
    MonteCarloRecognizedWithErrorBound L size ↔
      ∃ A : Algorithm.{u, v} X, ∃ δ : ℝ≥0∞, ∃ cutoff : X → ℕ,
        0 < δ ∧ A.MonteCarloRecognizesWithError L δ ∧
          A.RunsInStrictPolynomialTimeWith size cutoff ∧
            ∀ x : X, A.P x {ω : A.Ω x | A.cutOffResult cutoff x ω = (x ∈ L)} ≥
              1 - expErrorBound size x :=
  sorry

/-- A strict-time Monte Carlo recognition package yields its acceptance-probability view:
agreement of the cut-off simulation with the characteristic function of `L` with probability at
least `1 - 2^{-size x}` is the complement of its error mass `≤ 2^{-size x}`. -/
theorem monteCarloRecognizedWithErrorBound_of_recognizesStrictly {L : Set X} {size : X → ℕ}
    (h : MonteCarloRecognizesStrictly L size) : MonteCarloRecognizedWithErrorBound L size :=
  sorry

/-- `expErrorBound size x` is the `ℝ≥0∞` power `(2 : ℝ≥0∞) ^ (-((size x : ℕ) : ℤ))`. -/
theorem expErrorBound_def (size : X → ℕ) (x : X) :
    expErrorBound size x = (2 : ℝ≥0∞) ^ (-((size x : ℕ) : ℤ)) :=
  rfl

/-- Monotonicity of the Monte Carlo acceptance bound: a Monte Carlo recognizer of `L` with
acceptance lower bound `δ'` is also one with any smaller positive bound `δ`. -/
theorem monteCarloRecognizesWithError_mono {L : Set X} {A : Algorithm X}
    {δ δ' : ℝ≥0∞} (hδ : 0 < δ) (hδ' : A.MonteCarloRecognizesWithError L δ')
    (h : δ ≤ δ') : A.MonteCarloRecognizesWithError L δ :=
  sorry

end Algorithm

end ProbabilisticAlgorithm

end
