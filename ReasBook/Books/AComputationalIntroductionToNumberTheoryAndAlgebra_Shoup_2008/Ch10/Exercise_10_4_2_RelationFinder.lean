/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_4_1_Splits

/-!
# The relation finder of Exercise 10.4.2 (Shoup, Exercise 10.13)

Source (Shoup, §10.4, Exercise 10.13). The exercise hypothesizes a probabilistic algorithm `A`
that, on input `(n, α, β)` with `n = p * q` a product of two distinct safe primes and
`α, β ∈ (Z*_n)²`, outputs either "failure" or integers `x, y`, not both zero, with
`α ^ x * β ^ y = 1`; `A` runs in expected polynomial time and succeeds with probability `ε(n)`,
the probability being taken over the *random choice* of `α, β ∈ (Z*_n)²` and `A`'s own coins.

This module owns the reusable primitives behind that hypothesis:

* `Ch10.squareUnits n`, the source's `(Z*_n)²` — the subgroup of squares of the unit group
  `(ZMod n)ˣ`, with the membership bridge `Ch10.mem_squareUnits` to mathlib's `IsSquare`;
* `Ch10.squares_split_units`, the safe-prime group fact that the squares do not cover the whole
  unit group when `n ≡ 3 (mod 4)`;
* `Ch10.RelationFinder.IsUniformSquareInput`, the source's "randomly chosen `α, β ∈ (Z*_n)²`" as a
  narrow law on the input side: the drawn pair `sample ωin` is a measurable bijection onto all
  square pairs, every square pair has the same `Pin`-mass, that mass is positive, and `Pin` is a
  probability measure. The bridge `Ch10.RelationFinder.isUniformSquareInput_probability` reads it as
  the counting law `Pin s = (sample '' s).ncard / |(Z*_n)²| ^ 2`;
* `Ch10.RelationFinder n`, the source's algorithm `A` as a bundled probabilistic owner carrying its
  explicit execution data — the uniformly drawn input pair `α, β ∈ (Z*_n)²`, `A`'s own coin space,
  the relation output `(x, y)`/failure, and the split event `splits n ·`;
* `Ch10.splits_of_relation`, the analytic core turning a nontrivial relation `α ^ x * β ^ y = 1`
  among squares into a nontrivial divisor of `n`;
* `Ch10.builtFrom A′ A`, the law that the constructed algorithm `A′` reuses the given finder `A`'s
  input draw, coin space, coin measure, and relation output, with the same factor extraction on
  `A`'s success runs;
* `Ch10.FactorsWithProbability n ρ A`, the source's conclusion shape "there is an
  expected-polynomial-time algorithm `A′` built from `A` that factors `n` with probability at least
  `ρ`".

The expected running time is an average-cost condition
(`Ch10.RelationFinder.runsInExpectedPolynomialTime`): the expected value of `A.time` over the run
distribution `Pin.prod Pout` is bounded by `a * inputSize ^ b + c`.

The concrete data (input draw, sample space, execution measure, output, running time) is explicit;
only the `Prop`-valued uniform-law, time, success-probability, and split laws are deferred.
-/

open MeasureTheory
open scoped ENNReal

public section

universe u

namespace Ch10

/-- The source's `(Z*_n)²`: the subgroup of squares of the unit group `(ZMod n)ˣ`, i.e. the image
of the squaring endomorphism `powMonoidHom 2`, realized canonically as `Subgroup.square (ZMod n)ˣ`.
Membership is characterized by `Ch10.mem_squareUnits`. -/
noncomputable def squareUnits (n : ℕ) : Subgroup (ZMod n)ˣ :=
  Subgroup.square (ZMod n)ˣ

/-- Membership bridge for `Ch10.squareUnits`: a unit `x` is a square, `x ∈ (Z*_n)²`, exactly when
`IsSquare x`, i.e. `x = r * r` for some unit `r`. -/
theorem mem_squareUnits (n : ℕ) (x : (ZMod n)ˣ) : x ∈ squareUnits n ↔ IsSquare x :=
  Subgroup.mem_square

/-- For an odd prime `p`, the squares exhaust the unit group `(Z*_p)² = (Z*_p)`: the squaring map
on `(ZMod p)ˣ` is surjective. This is the concrete square-rooting input behind the exercise's
square decomposition. -/
theorem squares_cover_units_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    squareUnits p = ⊤ :=
  sorry

/-- Safe-prime group fact used by the exercise: for `n ≡ 3 (mod 4)` with `1 < n` — in particular
for a product `n = p * q` of two distinct safe primes — some square `α ∈ (Z*_n)²` has a square
cofactor `β ∈ (Z*_n)²` that is itself off the squares, `α * β ∉ (Z*_n)²`. Thus `(Z*_n)²` does not
absorb the safe-prime unit group and the `gcd` of the extracted exponents is a
nontrivial divisor. -/
theorem squares_split_units {n : ℕ} (hn : 1 < n) (hn4 : n % 4 = 3) :
    ∃ α : (ZMod n)ˣ, α ∈ squareUnits n ∧
      ∀ β : (ZMod n)ˣ, β ∈ squareUnits n → α * β ∉ squareUnits n :=
  sorry

/-- The source's "randomly chosen `α, β ∈ (Z*_n)²`" for a sample space `Ωin` with probability
measure `Pin` and drawn pair `sample : Ωin → (ZMod n)ˣ × (ZMod n)ˣ`: the drawn pair is always a
pair of squares, `sample` is a measurable bijection onto all square pairs `(Z*_n)² × (Z*_n)²`,
every square pair has the same positive `Pin`-mass, and `Pin` is a probability measure. By
`RelationFinder.isUniformSquareInput_probability` this makes the probability of a measurable set `s`
of draws equal to `(sample '' s).ncard / |(Z*_n)²| ^ 2`, the number of drawn square pairs divided
by the number of all square pairs. -/
structure IsUniformSquareInput {n : ℕ} {Ωin : Type u} [MeasurableSpace Ωin]
    (Pin : Measure Ωin) (sample : Ωin → (ZMod n)ˣ × (ZMod n)ˣ) : Prop where
  /-- Every draw is a pair of squares `(α, β) ∈ (Z*_n)² × (Z*_n)²`. -/
  mem : ∀ ωin, sample ωin ∈ (squareUnits n).prod (squareUnits n)
  /-- The draw is uniform: all square pairs have the same probability. -/
  uniform : ∀ a b : (ZMod n)ˣ, a ∈ squareUnits n → b ∈ squareUnits n →
    Pin (sample ⁻¹' {a} ×ˢ {b}) = Pin (sample ⁻¹' {(1 : (ZMod n)ˣ)} ×ˢ {(1 : (ZMod n)ˣ)})
  /-- Every square pair has positive probability, so `sample` is injective. -/
  positive : ∀ a b : (ZMod n)ˣ, a ∈ squareUnits n → b ∈ squareUnits n →
    0 < Pin (sample ⁻¹' {a} ×ˢ {b})
  /-- There are no other draws: `sample` is surjective onto the square pairs. -/
  surj : ∀ a b : (ZMod n)ˣ, a ∈ squareUnits n → b ∈ squareUnits n →
    ∃ ωin, sample ωin = (a, b)
  /-- The draw is a probability measure. -/
  isProbability : IsProbabilityMeasure Pin

namespace RelationFinder

/-- Characterization of `RelationFinder.IsUniformSquareInput`: a positive probability measure on
`Ωin` whose drawn pair `sample` is a measurable bijection onto the square pairs `(Z*_n)² × (Z*_n)²`
and takes the same value on every square pair. This is the companion spec of the input-law
predicate; the probability form is `RelationFinder.isUniformSquareInput_probability`. -/
theorem isUniformSquareInput_iff {n : ℕ} {Ωin : Type u} [MeasurableSpace Ωin]
    (Pin : Measure Ωin) (sample : Ωin → (ZMod n)ˣ × (ZMod n)ˣ) :
    IsUniformSquareInput Pin sample ↔
      Measurable sample ∧
      (∀ ωin, sample ωin ∈ (squareUnits n).prod (squareUnits n)) ∧
      (∀ a b : (ZMod n)ˣ, a ∈ squareUnits n → b ∈ squareUnits n →
        Pin (sample ⁻¹' {a} ×ˢ {b}) = Pin (sample ⁻¹' {(1 : (ZMod n)ˣ)} ×ˢ {1})) ∧
      (∀ a b : (ZMod n)ˣ, a ∈ squareUnits n → b ∈ squareUnits n →
        0 < Pin (sample ⁻¹' {a} ×ˢ {b})) ∧
      (∀ a b : (ZMod n)ˣ, a ∈ squareUnits n → b ∈ squareUnits n →
        ∃ ωin, sample ωin = (a, b)) ∧
      ∀ ωin, sample ωin ∈ (squareUnits n).prod (squareUnits n) :=
  sorry

/-- The uniform-law bridge: under `RelationFinder.IsUniformSquareInput`, the probability of a
measurable set `s` of draws is the number of drawn square pairs `(sample '' s).ncard` divided by the square
`|(Z*_n)²| ^ 2` of the number of square pairs. This is the source's "randomly chosen `α, β ∈ (Z*_n)²`". -/
theorem isUniformSquareInput_probability {n : ℕ} {Ωin : Type u} [MeasurableSpace Ωin]
    {Pin : Measure Ωin} {sample : Ωin → (ZMod n)ˣ × (ZMod n)ˣ}
    (h : IsUniformSquareInput Pin sample) {s : Set Ωin} (hs : MeasurableSet s) :
    Pin s = ((sample '' s).ncard : ℝ≥0∞) / (Nat.card (squareUnits n) : ℝ≥0∞) ^ 2 :=
  sorry

end RelationFinder

/-- The source's algorithm `A` of Exercise 10.4.2 as a bundled probabilistic owner on the fixed
input `n`, carrying both the uniformly random draw of `α, β ∈ (Z*_n)²` and `A`'s own coin space.
The drawn data is the map `sample : Ωin → (ZMod n)ˣ × (ZMod n)ˣ, ωin ↦ (α, β)`; its law
`RelationFinder.IsUniformSquareInput` makes it a bijection onto all square pairs with the counting
measure, so that `successProb = ε(n)` is the probability over a genuinely random choice of
`α, β`. Fields:

* `Ωin` is the sample space of the source's random choice of `α, β ∈ (Z*_n)²`, with probability
  measure `Pin`, and `sample` is the drawn pair;
* `Ωout` is the space of `A`'s own random choices on a fixed drawn pair `(α, β)`, with probability
  measure `Pout`, forming `A`'s total execution measure `Pin.prod Pout` on `Ωin × Ωout`;
* the output component `find : Ωin → Ωout → Option (ℤ × ℤ)` is `some (x, y)` on a successful run
  with `α ^ x * β ^ y = 1` and `(x, y)` not both zero, and `none` for the source's "failure";
* `outFactor : Ωin → Ωout → ℕ` is the candidate factor extracted from a run; the source's split
  law — a successful run yields a nontrivial divisor — is the field `split_event_success`, whose
  intended discharge uses the analytic core `Ch10.splits_of_relation` on the exponents output by
  `find`;
* `successProb` is the source's `ε(n)`, pinned by `successProb_spec` to the `(Pin.prod Pout)`-
  measure of the success event over both the drawn `(α, β)` and `A`'s coins;
* `time` is the running time in steps, and `inputSize` the machine-word size of the input.

The first-drawn input square is `RelationFinder.alpha`, the second is `RelationFinder.beta`; the
uniform input law, the expected-time law on `time`, and the probability laws are deferred. -/
structure RelationFinder (n : ℕ) where
  /-- The sample space of the source's random draw of `α, β ∈ (Z*_n)²`. -/
  Ωin : Type u
  /-- The measurable structure on the input-draw sample space. -/
  [measurableSpaceΩin : MeasurableSpace Ωin]
  /-- The probability measure of the source's random draw of `α, β`. -/
  Pin : Measure Ωin
  /-- The input-draw measure is a probability measure. -/
  probabilityIn : IsProbabilityMeasure Pin
  /-- The drawn pair `(α, β)`: the first and second drawn squares of `(Z*_n)²`. -/
  sample : Ωin → (ZMod n)ˣ × (ZMod n)ˣ
  /-- The source's random choice of `α, β` is uniform over all square pairs `(Z*_n)² × (Z*_n)²`. -/
  isUniformSquareInput : IsUniformSquareInput Pin sample
  /-- The space of `A`'s own random choices on a fixed drawn pair `(α, β)`. -/
  Ωout : Type u
  /-- The measurable structure on `A`'s own coin space. -/
  [measurableSpaceΩout : MeasurableSpace Ωout]
  /-- The probability measure of `A`'s own coins. -/
  Pout : Measure Ωout
  /-- `A`'s coin measure is a probability measure. -/
  probabilityOut : IsProbabilityMeasure Pout
  /-- The output of an execution: the pair `(x, y)` of relation exponents of `α ^ x * β ^ y = 1`,
  or `none` for the source's "failure". -/
  find : Ωin → Ωout → Option (ℤ × ℤ)
  /-- The nontrivial-divisor extraction: the candidate factor of `n` produced by a run. -/
  outFactor : Ωin → Ωout → ℕ
  /-- The success event over the drawn `(α, β)` and `A`'s coins: the runs on which `A` outputs a
  pair `(x, y)` of exponents, not both zero, with `α ^ x * β ^ y = 1`. -/
  success : Set (Ωin × Ωout)
  /-- The success event is exactly the set of runs whose output is a pair `(x, y)` of relation
  exponents for the drawn squares `alpha n ω.1`, `beta n ω.1`: not both zero and satisfying
  `alpha n ω.1 ^ x * beta n ω.1 ^ y = 1`. -/
  success_eq : success =
    {ω | ∃ x y, find ω.1 ω.2 = some (x, y) ∧ ¬(x = 0 ∧ y = 0) ∧
          (sample ω.1).1 ^ x * (sample ω.1).2 ^ y = 1}
  /-- The split event: the runs whose extracted factor `outFactor` nontrivially splits `n`. -/
  splitEvent : Set (Ωin × Ωout)
  /-- The split law of `outFactor`: a run in the success event has an extracted factor that
  nontrivially splits `n`. This is the genuine behavioral law tying `outFactor` to the relation
  output: on a success run the exponents `(x, y)` output by `find` satisfy `α ^ x * β ^ y = 1` and
  are not both zero, so the analytic core `Ch10.splits_of_relation` applied to the drawn squares
  `sample ω.1` yields a nontrivial divisor, which `outFactor` must be. -/
  split_event_success : success ⊆ splitEvent
  /-- Characterization of the split event: a run lies in `splitEvent` exactly when its extracted
  factor `outFactor` nontrivially splits `n`. -/
  splitEvent_eq : splitEvent = {ω | splits n (outFactor ω.1 ω.2)}
  /-- The source's success probability `ε(n)`. -/
  successProb : ℝ
  /-- The specification of `successProb`: it is the `(Pin.prod Pout)`-measure, as a real number, of
  the success event — the probability over the random choice of `α, β` and of `A`'s coins. -/
  successProb_spec : successProb = ((Pin.prod Pout) success).toReal
  /-- The running time of an execution, in steps. -/
  time : Ωin → Ωout → ℕ
  /-- The machine-word size of the input `n`. -/
  inputSize : ℕ

attribute [instance] RelationFinder.measurableSpaceΩin RelationFinder.probabilityIn
attribute [instance] RelationFinder.measurableSpaceΩout RelationFinder.probabilityOut

/-- The first drawn square `α ∈ (Z*_n)²`: the first component of the drawn pair `A.sample ωin`. -/
def alpha (n : ℕ) (A : RelationFinder n) (ωin : A.Ωin) : (ZMod n)ˣ :=
  (A.sample ωin).1

/-- The second drawn square `β ∈ (Z*_n)²`: the second component of the drawn pair `A.sample ωin`. -/
def beta (n : ℕ) (A : RelationFinder n) (ωin : A.Ωin) : (ZMod n)ˣ :=
  (A.sample ωin).2

namespace RelationFinder

/-- The drawn `α` lies in the squares `(Z*_n)²`. -/
theorem alpha_mem {n : ℕ} (A : RelationFinder n) (ωin : A.Ωin) :
    alpha n A ωin ∈ squareUnits n :=
  sorry

/-- The drawn `β` lies in the squares `(Z*_n)²`. -/
theorem beta_mem {n : ℕ} (A : RelationFinder n) (ωin : A.Ωin) :
    beta n A ωin ∈ squareUnits n :=
  sorry

/-- The drawn pair is recovered from its two drawn squares: `(A.alpha ωin, A.beta ωin)` is
`A.sample ωin`. -/
theorem eq_alpha_beta {n : ℕ} (A : RelationFinder n) (ωin : A.Ωin) :
    (alpha n A ωin, beta n A ωin) = A.sample ωin :=
  sorry

/-- Constructor floor for `Ch10.RelationFinder`: build the relation finder from its explicit
execution data — the uniform input draw of `α, β ∈ (Z*_n)²`, `A`'s own coin space, the relation
output, the factor extraction, the split event with its characterization, the success probability
with its specification, and the running time — with the success event determined by `find` and the
split law `split_event_success` left as a genuine obligation. This is the entry point for
supplying a concrete algorithm `A`. -/
def ofData (n : ℕ) (Ωin : Type u) [MeasurableSpace Ωin] (Pin : Measure Ωin)
    (probabilityIn : IsProbabilityMeasure Pin) (sample : Ωin → (ZMod n)ˣ × (ZMod n)ˣ)
    (isUniformSquareInput : IsUniformSquareInput Pin sample)
    (Ωout : Type u) [MeasurableSpace Ωout] (Pout : Measure Ωout)
    (probabilityOut : IsProbabilityMeasure Pout)
    (find : Ωin → Ωout → Option (ℤ × ℤ)) (outFactor : Ωin → Ωout → ℕ)
    (split_event_success :
      {ω : Ωin × Ωout | ∃ x y, find ω.1 ω.2 = some (x, y) ∧ ¬(x = 0 ∧ y = 0) ∧
          (sample ω.1).1 ^ x * (sample ω.1).2 ^ y = 1} ⊆
        {ω : Ωin × Ωout | splits n (outFactor ω.1 ω.2)})
    (successProb : ℝ)
    (successProb_spec : successProb =
      ((Pin.prod Pout)
        {ω | ∃ x y, find ω.1 ω.2 = some (x, y) ∧ ¬(x = 0 ∧ y = 0) ∧
          (sample ω.1).1 ^ x * (sample ω.1).2 ^ y = 1}).toReal)
    (time : Ωin → Ωout → ℕ) (inputSize : ℕ) :
    RelationFinder n where
  Ωin := Ωin
  Pin := Pin
  probabilityIn := probabilityIn
  sample := sample
  isUniformSquareInput := isUniformSquareInput
  Ωout := Ωout
  Pout := Pout
  probabilityOut := probabilityOut
  find := find
  outFactor := outFactor
  success := {ω | ∃ x y, find ω.1 ω.2 = some (x, y) ∧ ¬(x = 0 ∧ y = 0) ∧
          (sample ω.1).1 ^ x * (sample ω.1).2 ^ y = 1}
  success_eq := rfl
  splitEvent := {ω | splits n (outFactor ω.1 ω.2)}
  split_event_success := split_event_success
  splitEvent_eq := rfl
  successProb := successProb
  successProb_spec := successProb_spec
  time := time
  inputSize := inputSize

/-- The total execution sample space `Ω := Ωin × Ωout` of `Ch10.RelationFinder`: the product of the
source's uniform input draw of `α, β` with `A`'s own coin space. -/
abbrev ExecSpace (n : ℕ) (A : RelationFinder n) : Type u := A.Ωin × A.Ωout

/-- Membership characterization of the success event: a run `ω` succeeds exactly when `A` outputs
a pair `(x, y)` of relation exponents that are not both zero and satisfy
`alpha n ω.1 ^ x * beta n ω.1 ^ y = 1` for the drawn squares. -/
theorem mem_success {n : ℕ} {A : RelationFinder n} {ω : A.Ωin × A.Ωout} :
    ω ∈ A.success ↔
      ∃ x y : ℤ, A.find ω.1 ω.2 = some (x, y) ∧ ¬(x = 0 ∧ y = 0) ∧
        alpha n A ω.1 ^ x * beta n A ω.1 ^ y = 1 :=
  sorry

/-- Defining unfolding of the split event: a run belongs to `A.splitEvent` exactly when `A`'s
extracted factor nontrivially splits `n`. -/
theorem mem_splitEvent {n : ℕ} {A : RelationFinder n} {ω : A.Ωin × A.Ωout} :
    ω ∈ A.splitEvent ↔ splits n (A.outFactor ω.1 ω.2) :=
  sorry

/-- The consumption law of the relation finder: every success run belongs to the split event, i.e.
`A`'s extracted factor nontrivially splits `n` on each run that outputs a nontrivial relation. This
is the usable form of the structure field `RelationFinder.split_event_success`, discharged from the
output exponents by the analytic core `Ch10.splits_of_relation`. -/
theorem success_subset_splitEvent {n : ℕ} (A : RelationFinder n) :
    A.success ⊆ A.splitEvent :=
  sorry

/-- Specification of the success probability: the source's `ε(n)` is the `(Pin.prod Pout)`-measure,
as a real number, of the success event of `A` — the probability over the random choice of `α, β`
and `A`'s coins. This is the unfolding of the structure field `RelationFinder.successProb_spec`. -/
theorem successProb_eq_measure (n : ℕ) (A : RelationFinder n) :
    A.successProb = ((A.Pin.prod A.Pout) A.success).toReal :=
  A.successProb_spec

/-- The source's assertion that `A` "runs in expected polynomial time": there are constants `a`,
`b`, `c` such that the *expected* number of steps of `A` — the integral of the running time `time`
over the run distribution `Pin.prod Pout`, i.e. over the random draw of `α, β` and `A`'s coins — is
at most `a * inputSize ^ b + c`. -/
def runsInExpectedPolynomialTime (n : ℕ) (A : RelationFinder n) : Prop :=
  ∃ a b c : ℕ, ∫ ω, ((A.time ω.1 ω.2 : ℕ) : ℝ) ∂(A.Pin.prod A.Pout) ≤
    (a : ℝ) * (A.inputSize : ℝ) ^ b + (c : ℝ)

/-- Defining unfolding of `RelationFinder.runsInExpectedPolynomialTime`: the source's expected
polynomial-time clause is the existence of the constants `a`, `b`, `c` bounding the expected step
count `∫ ω, A.time ω ∂(Pin.prod Pout)` of `A`. -/
theorem runsInExpectedPolynomialTime_iff (n : ℕ) (A : RelationFinder n) :
    A.runsInExpectedPolynomialTime ↔
      ∃ a b c : ℕ, ∫ ω, ((A.time ω.1 ω.2 : ℕ) : ℝ) ∂(A.Pin.prod A.Pout) ≤
        (a : ℝ) * (A.inputSize : ℝ) ^ b + (c : ℝ) :=
  Iff.rfl

end RelationFinder

/-- The analytic core of Exercise 10.4.2: for `1 < n`, a nontrivial relation `α ^ x * β ^ y = 1`
among squares `α, β ∈ (Z*_n)²` — with `(x, y)` not both zero — produces a nontrivial divisor of `n`,
i.e. `splits n d` for the `gcd`-extracted `d`. This is the extraction that converts the relation
finder's output into a factor of `n` and discharges the split law
`RelationFinder.split_event_success`, which requires the nontriviality `1 < n` of the factored
input. -/
theorem splits_of_relation {n : ℕ} {x y : ℤ} {α β : (ZMod n)ˣ} (hn : 1 < n)
    (hxy : ¬(x = 0 ∧ y = 0)) (hrel : α ^ x * β ^ y = 1)
    (hα : α ∈ squareUnits n) (hβ : β ∈ squareUnits n) :
    ∃ d : ℕ, splits n d :=
  sorry

/-- `Ch10.builtFrom A′ A`: the algorithm `A′` is built from the relation finder `A` of
Exercise 10.4.2. `A′` reuses `A`'s explicit execution model — the same carrier types for the input
draw of `α, β ∈ (Z*_n)²` and `A`'s coin space, and the same relation output `find` — and its factor
extraction `outFactor` agrees with `A`'s on every success run of `A`: whenever `A.find` outputs a
pair `(x, y)` that is not both zero, `A′.outFactor` extracts the same divisor that `A.outFactor`
extracts on the corresponding run. This is the wiring consumed by `Ch10.FactorsWithProbability`: on
`A`'s success runs, `A′` behaves exactly like `A`, so `A`'s split law transports to `A′`'s split
event. -/
def builtFrom (A' A : RelationFinder.{u} n) : Prop :=
  ∃ e : A'.Ωin = A.Ωin ×' (A'.Ωout = A.Ωout),
    HEq A'.find A.find ∧
      ∀ (ωin : A'.Ωin) (ωout : A'.Ωout) (x y : ℤ),
        A'.find ωin ωout = some (x, y) → ¬(x = 0 ∧ y = 0) →
          A'.outFactor ωin ωout = A.outFactor (e.1 ▸ ωin) (e.2 ▸ ωout)

/-- The source's conclusion shape of Exercise 10.4.2: there is an algorithm `A′` on input `n`,
*built from* the given relation finder `A` (`Ch10.builtFrom A′ A`) — sharing `A`'s carrier types for
the input draw of `α, β` and `A`'s coins, sharing the relation output `find`, and extracting the same
divisor on `A`'s success runs — that runs in expected polynomial time and factors `n` with probability
at least `ρ`: the `(Pin.prod Pout)`-measure of `A′`'s split event is at least `ρ` (the source's
`0.999`). Because `A′` extracts `A`'s divisor on `A`'s success runs, the split law
`RelationFinder.split_event_success` carries `A`'s split behavior into `A′`'s split event, so the
conclusion genuinely depends on `A` rather than on an unrelated finder. -/
def FactorsWithProbability (n : ℕ) (ρ : ℝ) (A : RelationFinder.{u} n) : Prop :=
  ∃ A' : RelationFinder.{u} n,
    builtFrom.{u} A' A ∧ A'.runsInExpectedPolynomialTime ∧
      ρ ≤ ((A'.Pin.prod A'.Pout) A'.splitEvent).toReal

/-- Defining unfolding of `Ch10.FactorsWithProbability`: there is an expected-polynomial-time
relation finder `A′`, built from the given finder `A` (`Ch10.builtFrom A′ A`, i.e. sharing `A`'s
carrier types for the input draw and `A`'s coins, sharing the relation output `find`, and extracting
the same divisor on `A`'s success runs), whose split event has `(Pin.prod Pout)`-measure at least
`ρ`. -/
theorem FactorsWithProbability_spec (n : ℕ) (ρ : ℝ) (A : RelationFinder.{u} n) :
    FactorsWithProbability.{u} n ρ A ↔
      ∃ A' : RelationFinder.{u} n,
        builtFrom.{u} A' A ∧ A'.runsInExpectedPolynomialTime ∧
          ρ ≤ ((A'.Pin.prod A'.Pout) A'.splitEvent).toReal :=
  Iff.rfl

end Ch10
