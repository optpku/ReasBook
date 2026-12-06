/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.HasLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_1_ExecutionDistribution

/-!
# Running time and output of a probabilistic algorithm on a fixed input (§9.1.2)

For a probabilistic algorithm `A` halting with probability one on a fixed input `x`, the source
defines two random variables on the sample space `Ω` of exact execution paths, using the
execution distribution of §9.1.2: the running time `Z(ω) = |ω|` and the output `Y(ω)` produced by
`A` on `x` when `ω` drives its execution.

This module owns the reusable bundled object: an `ExecutionDistribution Ω` (from
`Ch9.Definition_9_2_1_ExecutionDistribution`, carrying `Ω`, its length `|·|` and its measure `P`)
together with an explicit output map `Y : Ω → V`. The source-specific sample space `ExactPath`,
its §9.1.2 law `exactWeightProb`, the exact-path distribution `exactDistribution`, and the run
`exactRunningTimeAndOutput` belong to `Ch9.Definition_9_2_6_ExactPathSpan`. The running time `Z` is *derived* from the
length, not stored, so the source clause `Z(ω) = |ω|` is definitional. The law of the output is
the pushforward `Measure.map Y P`.

The map `Y` is supplied by the caller: the source's "output produced by `A` using `ω`" needs a
machine/instruction model for `A`, which this project deliberately does not invent.
-/

open MeasureTheory

@[expose] public section

universe u v

namespace ProbabilisticAlgorithm

/-- The two random variables attached by the source to a run of a probabilistic algorithm on a
fixed input: the execution distribution on the sample space `Ω` of exact execution paths
(containing the measure `P` and the path length `|·|`), and the output map `Y` recording the
output produced by the algorithm when `ω` drives its execution. The running time `Z` is the
derived map `RunningTimeAndOutput.Z`, i.e. the distribution's length. -/
structure RunningTimeAndOutput (Ω : Type u) [MeasurableSpace Ω] (V : Type v)
    [MeasurableSpace V] where
  /-- The execution distribution on `Ω` of the algorithm on the fixed input: its measure `P` and
  path length `|·|` (the source's §9.1.2 distribution). -/
  distribution : ExecutionDistribution Ω
  /-- The source's `Y`: the output produced by the algorithm on the fixed input when `ω` drives
  the execution. -/
  Y : Ω → V

namespace RunningTimeAndOutput

variable {Ω : Type u} [MeasurableSpace Ω] {V : Type v} [MeasurableSpace V]

/-- Structure-floor constructor: assemble the run's running time and output data from an
execution distribution `D` and an explicit output map `Y`. Both non-`Prop` fields are real terms
supplied by the caller; no instance is registered for the structure. -/
def ofDistribution (D : ExecutionDistribution Ω) (Y : Ω → V) : RunningTimeAndOutput Ω V where
  distribution := D
  Y := Y

/-- Spec of the floor constructor on the distribution: `ofDistribution D Y` runs under `D`. -/
@[simp] theorem ofDistribution_distribution (D : ExecutionDistribution Ω) (Y : Ω → V) :
    (ofDistribution D Y).distribution = D := sorry

/-- The source's running time `Z(ω) := |ω|`, derived from the execution distribution's length
rather than stored as a separate field. -/
def Z (R : RunningTimeAndOutput Ω V) (ω : Ω) : ℕ := R.distribution.length ω

/-- Normal-form companion for `Z`: the running time at `ω` is the execution path length. -/
theorem Z_apply (R : RunningTimeAndOutput Ω V) (ω : Ω) :
    R.Z ω = R.distribution.length ω := sorry

/-- Spec of the floor constructor on the running time: `ofDistribution D Y` has
`Z ω = D.length ω`. -/
theorem ofDistribution_Z (D : ExecutionDistribution Ω) (Y : Ω → V) (ω : Ω) :
    (ofDistribution D Y).Z ω = D.length ω := sorry

/-- Spec of the floor constructor on the output: `ofDistribution D Y` has output map `Y`. -/
theorem ofDistribution_Y (D : ExecutionDistribution Ω) (Y : Ω → V) :
    (ofDistribution D Y).Y = Y := sorry

/-- The law of the output random variable `Y` under the execution distribution: the pushforward
`Measure.map Y P` on `V`. -/
noncomputable def outputLaw (R : RunningTimeAndOutput Ω V) : Measure V :=
  @Measure.map Ω V _ _ R.Y R.distribution.P

/-- Apply/membership companion for the output law: for a measurable set `s ⊆ V`, the
probability that the output of the run lies in `s` is the measure of its preimage `Y ⁻¹' s`. -/
theorem outputLaw_apply (R : RunningTimeAndOutput Ω V) (hY : AEMeasurable R.Y R.distribution.P)
    {s : Set V} (hs : MeasurableSet s) :
    R.outputLaw s = R.distribution.P (R.Y ⁻¹' s) := sorry

/-- Transport companion: the output law of a run is a probability measure, since it is the image
of the execution distribution's probability measure under an a.e. measurable output map. -/
theorem outputLaw_isProbabilityMeasure (R : RunningTimeAndOutput Ω V)
    (hY : AEMeasurable R.Y R.distribution.P) : IsProbabilityMeasure R.outputLaw := sorry

/-- Bridge to mathlib's `ProbabilityTheory.HasLaw`: the output law is exactly the law of `Y`
under the execution distribution `P`. -/
theorem outputLaw_hasLaw (R : RunningTimeAndOutput Ω V) (hY : AEMeasurable R.Y R.distribution.P) :
    ProbabilityTheory.HasLaw R.Y R.outputLaw R.distribution.P := sorry

end RunningTimeAndOutput

end ProbabilisticAlgorithm

end
