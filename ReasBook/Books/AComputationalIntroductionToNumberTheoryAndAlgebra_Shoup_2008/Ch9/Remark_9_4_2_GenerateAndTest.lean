/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Geometric

/-!
# The generate-and-test loop of §9.3

This module owns the reusable setup of the "generate and test" paradigm of §9.3: two
probabilistic algorithms `A` and `B` combined into the loop

`C(x) : repeat y ← A(x) until B(x, y); output y`

for a fixed input `x`. The source fixes this loop once and then studies three derived
random variables throughout the section:

* `L`, the total number of loop steps of `C`;
* `Z`, the total running time of `C`;
* `Youtput`, the output of `C`;

together with the first-step random variables `Z₁` (running time of the first loop
step), `Y₁` (the value assigned to `y` in the first step) and the event `H₁`
that `C` halts in the first loop step.

Everything is carried over an ambient sample space `Ω` with a probability measure `P`
modelling the execution distribution, following the `BallsAndBins.Setup` precedent of §8.6.
The concrete data (the algorithms, the input, the measure and the random variables) is
explicit; the only deferred content is the `Prop`-valued law/computation content of the
companion specification lemmas.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

universe u v

/-- The data of the generate-and-test loop `C` of §9.3, built from two probabilistic
algorithms `A`, `B` and a fixed input `x`. The sample space `Ω` with its measurable space and
the execution probability measure `P` model one run of `C`; the fields `A`, `B`, `x` record the
loop body, and `L`, `Z`, `Z₁`, `Y₁`, `H₁`, `Youtput` are the random variables and event that the
source attaches to `C`. -/
structure GenerateAndTest (Ω : Type u) [MeasurableSpace Ω] where
  /-- The input type of the algorithms. -/
  X : Type v
  /-- The output type of `A`, i.e. the type of the loop variable `y`. -/
  Y : Type v
  [measurableSpaceY : MeasurableSpace Y]
  /-- The fixed input `x` on which `C` is run. -/
  x : X
  /-- The generator `A`: one application of `A(x)` returns the value `A ω` offered for `y`. -/
  A : Ω → Y
  /-- The test `B`: `B y ω` is the true/false verdict `B(x, y)` on the offered value `y`. -/
  B : Y → Ω → Bool
  /-- The execution probability measure `P` on the sample space `Ω`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- `T`, the set of possible outputs of `A(x)`. -/
  T : Set Y
  /-- `L`, the total number of loop steps of `C`. -/
  L : Ω → ℕ
  /-- `Z`, the total running time of `C`. -/
  Z : Ω → ℝ≥0∞
  /-- `Z₁`, the running time of the first loop step of `C`. -/
  Z₁ : Ω → ℝ≥0∞
  /-- `Y₁`, the value assigned to `y` in the first loop step of `C`. -/
  Y₁ : Ω → Y
  /-- `H₁`, the event that `C` halts in the first loop step. -/
  H₁ : Set Ω
  /-- `Youtput`, the output of `C`. -/
  Youtput : Ω → Y
  /-- The first-step halting rule: the loop halts in the first step exactly when the test `B`
  accepts the value drawn by `A`, mirroring `ProbabilisticAlgorithm.RepeatUntil.L_spec`. -/
  hH₁ : ∀ ω : Ω, ω ∈ H₁ ↔ B (A ω) ω = true
  /-- The output clause: the output of `C` is a value accepted by the test on its last
  iteration, i.e. `B (Youtput ω) ω = true`. -/
  hOutput : ∀ ω : Ω, B (Youtput ω) ω = true
  /-- The output map `Youtput` is measurable, so that its law `Measure.map Youtput P` is a
  probability measure. -/
  measurable_Youtput : Measurable Youtput
  /-- The possible-output set `T` is the set of values the generator `A` can return. -/
  hT : T = Set.range A

attribute [instance] GenerateAndTest.measurableSpaceY

namespace GenerateAndTest

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The derived data of the generate-and-test loop `C` other than the possible-output set `T`:
the random variables `L`, `Z`, `Z₁`, `Y₁`, `Youtput` and the halting event `H₁`, together with
the two source clauses (`hH₁` the first-step halting rule, `hOutput` the output clause). -/
structure DerivedData (Ω : Type u) [MeasurableSpace Ω] (Y : Type v) [MeasurableSpace Y]
    (A : Ω → Y) (B : Y → Ω → Bool) where
  /-- The total number of loop steps of `C`. -/
  L : Ω → ℕ
  /-- The total running time of `C`. -/
  Z : Ω → ℝ≥0∞
  /-- The running time of the first loop step of `C`. -/
  Z₁ : Ω → ℝ≥0∞
  /-- The value assigned to `y` in the first loop step of `C`. -/
  Y₁ : Ω → Y
  /-- The output of `C`. -/
  Youtput : Ω → Y
  /-- The event that `C` halts in the first loop step. -/
  H₁ : Set Ω
  /-- The first-step halting rule. -/
  hH₁ : ∀ ω : Ω, ω ∈ H₁ ↔ B (A ω) ω = true
  /-- The output clause: `Youtput` is a value accepted by the test. -/
  hOutput : ∀ ω : Ω, B (Youtput ω) ω = true
  /-- The output map is measurable. -/
  measurable_Youtput : Measurable Youtput

/-- Assemble the generate-and-test loop `C` from a concrete generator `A`, a concrete test `B`,
a fixed input `x`, an execution probability measure `P`, an explicit possible-output set `T`
with its range condition, and the derived data `D`; the linking rules `hH₁`, `hOutput` and `hT`
come from `D` and from `T = Set.range A`. -/
def ofData {X Y : Type v} [MeasurableSpace Y] (x : X) (A : Ω → Y) (B : Y → Ω → Bool)
    (P : Measure Ω) (isProbabilityMeasure : IsProbabilityMeasure P) (T : Set Y)
    (hT : T = Set.range A) (D : DerivedData Ω Y A B) : GenerateAndTest Ω where
  X := X
  Y := Y
  x := x
  A := A
  B := B
  P := P
  isProbabilityMeasure := isProbabilityMeasure
  T := T
  L := D.L
  Z := D.Z
  Z₁ := D.Z₁
  Y₁ := D.Y₁
  H₁ := D.H₁
  Youtput := D.Youtput
  hH₁ := D.hH₁
  hOutput := D.hOutput
  measurable_Youtput := D.measurable_Youtput
  hT := hT

/-- The generate-and-test loop `C` built from two concrete algorithms `A`, `B`, a fixed input
`x` and the execution measure `P`: the companion constructor that fills all fields with real
data. The possible-output set `T` with its range condition, and the derived random variables
`L`, `Z`, `Z₁`, `Y₁`, `Youtput`, `H₁`, are supplied explicitly, and the two source clauses (the
first-step halting rule and the output clause) are hypotheses. -/
def ofAlgorithms {X Y : Type v} [MeasurableSpace Y] (x : X) (A : Ω → Y) (B : Y → Ω → Bool)
    (P : Measure Ω) (isProbabilityMeasure : IsProbabilityMeasure P) (T : Set Y)
    (hT : T = Set.range A) (L : Ω → ℕ) (Z Z₁ : Ω → ℝ≥0∞) (Y₁ Youtput : Ω → Y) (H₁ : Set Ω)
    (hH₁ : ∀ ω : Ω, ω ∈ H₁ ↔ B (A ω) ω = true)
    (hOutput : ∀ ω : Ω, B (Youtput ω) ω = true) (hYoutput : Measurable Youtput) :
    GenerateAndTest Ω :=
  ofData x A B P isProbabilityMeasure T hT
    ⟨L, Z, Z₁, Y₁, Youtput, H₁, hH₁, hOutput, hYoutput⟩

/-- The running time of the `n`-th step is `Z₁` when `C` has not yet halted before
that step and zero afterwards: the source's description of the per-step costs `Z i`,
with `Z i = 0` when `L < i`. -/
def iterationRuntime (C : GenerateAndTest Ω) (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if C.L ω < i then 0 else C.Z₁ ω

/-- Membership in the event `H₁`: `C` halts in the first loop step exactly when the test `B`
accepts the first value `A ω`. -/
theorem mem_H₁_iff (C : GenerateAndTest Ω) (ω : Ω) :
    ω ∈ C.H₁ ↔ C.B (C.A ω) ω = true :=
  C.hH₁ ω

/-- Unfolding lemma for `C.T`, the set of possible outputs of `A(x)`: it is exactly the range of
the generator `A` on `Ω`. -/
theorem T_eq_range (C : GenerateAndTest Ω) : C.T = Set.range C.A :=
  C.hT

/-- The output clause: the output of `C` is a value accepted by the test,
`B (Youtput ω) ω = true`. -/
theorem output_accepted (C : GenerateAndTest Ω) (ω : Ω) :
    C.B (C.Youtput ω) ω = true :=
  C.hOutput ω

/-- Specification of the total running time `Z` as the sum of the per-step runtimes
`Z i = Z₁` while the loop has not halted, i.e. `Z = ∑_{i ≥ 1} Z i`. -/
theorem Z_eq_tsum_iterationRuntime (C : GenerateAndTest Ω) (ω : Ω) :
    C.Z ω = ∑' i : ℕ, C.iterationRuntime (i + 1) ω := sorry

/-- Unfolding lemma for the first-step runtime: `C.Z₁` is the running time of the first
loop step, so `iterationRuntime C 1 = C.Z₁` on the event that `C` has not halted earlier. -/
theorem iterationRuntime_one (C : GenerateAndTest Ω) (ω : Ω) :
    C.iterationRuntime 1 ω = C.Z₁ ω := sorry

/-- On the first-step halting event `H₁` the value drawn in the first step is accepted by the
test, `B (Y₁ ω) ω = true`. -/
theorem B_Y₁_on_H₁ (C : GenerateAndTest Ω) {ω : Ω} (h : ω ∈ C.H₁) :
    C.B (C.Y₁ ω) ω = true := sorry

end GenerateAndTest

end
