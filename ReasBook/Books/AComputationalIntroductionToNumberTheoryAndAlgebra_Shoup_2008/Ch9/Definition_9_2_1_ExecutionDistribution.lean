/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_2_1_HaltsAlmostSurely

/-!
# The execution distribution of a probabilistic algorithm (§9.1.1)

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 296.






This module owns that object. Following the source, the distribution is attached to one
execution: an ambient sample space `Ω` of *exact execution paths*, together with a length
function `length : Ω → ℕ` (the source's `|ω|`) and a probability measure `P : Measure Ω` whose
point masses are the source's weight `P ω = 2^{-|ω|}`. The carrier `Ω` and its `length` are
explicit data, so nothing is invented about a concrete machine/instruction model for `A`
(cf. `Ch9/Definition_9_2_2_ExecutionPath`, which fixes the same restraint for execution paths).

The two defining facts are the probability law `IsProbabilityMeasure P` (the source's "`α = 1`"
normalization, supplied per algorithm/input by Theorem 9.1) and the point-mass law
`weight : ∀ ω, P {ω} = (2 : ℝ≥0∞) ^ (-((length ω : ℤ)))`, both recorded as proof-valued fields and
left as obligations. The non-`Prop` data (`length` and `P`) is explicit.

Downstream, Remark 9.2.1's halting-probability predicate `HaltsWithProbabilityOne` consumes this
distribution's measure `D.P`, and the strictly bounded model of §9.2
(`Ch9/Exercise_9_3_1_StrictBounded`) is the uniform-on-execution-paths special case.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- The source's distribution associated with a probabilistic algorithm `A` on a fixed input `x`
(§9.1.1): the discrete probability distribution modelling `A`'s execution on `x`, carried by an
ambient sample space `Ω` of exact execution paths with a length function `length` (the source's
`|ω|`) and a probability measure `P` whose point masses are `P {ω} = 2^{-|ω|}`. The measure `P`
and the length are explicit data; the probability law and the point-mass law are proof-valued
fields, since the source obtains them per algorithm/input (Theorem 9.1) rather than declaring
them. Distinct algorithm/input pairs furnish distinct values, matching the source's observation
that "every algorithm/input pair yields a different distribution". -/
structure ExecutionDistribution (Ω : Type u) [MeasurableSpace Ω] where
  /-- The source's `|ω|`: the length of the exact execution path `ω`. -/
  length : Ω → ℕ
  /-- The distribution's measure `P` on the sample space of exact execution paths. -/
  P : Measure Ω
  /-- The distribution assigns total mass one, the source's `α = 1` normalization (Theorem 9.1). -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The source's point-mass law `P ω = 2^{-|ω|}`: each exact execution path `ω` carries the
  weight `(2 : ℝ≥0∞) ^ (-((length ω : ℤ)))`. -/
  weight : ∀ ω, P {ω} = (2 : ℝ≥0∞) ^ (-((length ω : ℤ)))


namespace ExecutionDistribution

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Structure-floor constructor: assemble an `ExecutionDistribution` from the concrete data of a
single execution — the length function `length`, the measure `P` and its probability law — with
the point-mass law `hweight`. Every non-`Prop` field is a real term supplied by the caller; no
instance is registered for the structure. -/
def ofLengthWeight (length : Ω → ℕ) (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (hweight : ∀ ω, P {ω} = (2 : ℝ≥0∞) ^ (-((length ω : ℤ)))) : ExecutionDistribution Ω where
  length := length
  P := P
  isProbabilityMeasure := hP
  weight := hweight

/-- Spec/normal-form projection of the source's point-mass law: the weight of an exact execution
path `ω` under `D.P` is exactly `2^{-|ω|}`, i.e. `(2 : ℝ≥0∞) ^ (-((D.length ω : ℤ)))`. This is the
source's `P(ω) := 2^{-|ω|}` read off the distribution. -/
theorem weight_apply (D : ExecutionDistribution Ω) (ω : Ω) :
    D.P {ω} = (2 : ℝ≥0∞) ^ (-((D.length ω : ℤ))) :=
  sorry

/-- Normalization companion: the distribution's total mass is one, the source's `α = 1`,
inherited from the probability law field `D.isProbabilityMeasure`. -/
theorem isProbabilityMeasure_mass (D : ExecutionDistribution Ω) : D.P Set.univ = 1 :=
  sorry

/-- Bridge to the ambient halting-probability predicate of Remark 9.2.1: relative to the
distribution `D` of `A` on `x`, `A` halts with probability one exactly when its halting event
carries `D.P`-measure one. This exposes `D.P` in the form expected downstream. -/
theorem haltsWithProbabilityOne_iff (D : ExecutionDistribution Ω) (halt : Set Ω) :
    HaltsWithProbabilityOne D.P halt ↔ D.P halt = 1 :=
  sorry

end ExecutionDistribution

end ProbabilisticAlgorithm

end
