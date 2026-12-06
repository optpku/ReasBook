/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_7

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_1_ExecutionDistribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_2_ExecutionPath
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Definition 9.2.1: the distribution of a probabilistic algorithm on a fixed input (§9.1.1)

The source opens §9.1.1 ("Defining the distribution") by noting that a single probability
distribution usable for *all* algorithms and *all* inputs, while constructible in principle,
"would require notions from the theory of probability more advanced than those we developed in the
previous chapter". The item therefore defines, for a given probabilistic algorithm `A` and input
`x`, a discrete probability distribution modelling `A`'s execution on `x`, so that "every
algorithm/input pair yields a different distribution". In the source this distribution has sample
space the exact execution paths, with point mass `P(ω) = 2^{-|ω|}`.

The reusable owner is the bundled structure
`ProbabilisticAlgorithm.ExecutionDistribution`, owned by the directly importable foundation
module `Ch9.Definition_9_2_1_ExecutionDistribution` (namespace `ProbabilisticAlgorithm`). This
file keeps the labeled source-facing entry, its companion API, and a labeled `#check` block
recording the canonical anchors `MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure` and
`PMF.ofFinset`. The per-algorithm/input reading "every algorithm/input pair yields a different
distribution" is expressed by the exact-execution-path specialization below.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- Definition 9.2.1: the discrete probability distribution that models a probabilistic algorithm
`A`'s execution on a fixed input `x`. It is owned by the bundled structure
`ProbabilisticAlgorithm.ExecutionDistribution` on an ambient sample space `Ω` of exact execution
paths, with explicit length `length` (the source's `|ω|`) and measure `P` whose point masses obey
`P {ω} = 2^{-|ω|}`. Defined for a given algorithm/input pair, so a different pair yields a
different distribution. -/
abbrev executionDistributionOn (Ω : Type u) [MeasurableSpace Ω] := ExecutionDistribution Ω

/-- Normal-form companion for the labeled owner `executionDistributionOn`: the source's
distribution of `A` on `x` is an `ExecutionDistribution Ω`, i.e. the abbreviation unfolds to the
bundled owner carrying the measure `P` and the length `length`. Exposes the underlying owner so
downstream consumers can project its fields. -/
theorem executionDistributionOn_def {Ω : Type u} [MeasurableSpace Ω]
    (D : executionDistributionOn Ω) :
    D = (⟨D.length, D.P, D.isProbabilityMeasure, D.weight⟩ : ExecutionDistribution Ω) :=
  sorry

/-- Definition 9.2.1, exact-execution-path reading: the distribution that a probabilistic
algorithm `A` associates with a fixed input `x`, presented on the canonical carrier
`ExecutionPath ℓ` of length-`ℓ` execution paths together with the measure `P` of `A` on `x` whose
point masses are `P {w} = 2^{-ℓ}`. This is the source's distribution "modelling `A`'s execution on
input `x`" on its exact execution paths; the per-pair dependence is explicit in `ℓ` and `P`. -/
def executionDistribution (ℓ : ℕ) (P : Measure (ExecutionPath ℓ))
    (hP : IsProbabilityMeasure P)
    (hweight : ∀ w, P {w} = (2 : ℝ≥0∞) ^ (-((ℓ : ℤ)))) :
    ExecutionDistribution (ExecutionPath ℓ) :=
  ExecutionDistribution.ofLengthWeight (fun _ ↦ ℓ) P hP hweight

/-- The exact-execution-path distribution of Definition 9.2.1 carries the source's point-mass
law `P ω = 2^{-|ω|}`: on a length-`ℓ` execution path `w`, the weight under
`executionDistribution ℓ P hP hweight` is `2^{-ℓ}`. -/
theorem executionDistribution_weight (ℓ : ℕ) (P : Measure (ExecutionPath ℓ))
    (hP : IsProbabilityMeasure P) (hweight : ∀ w, P {w} = (2 : ℝ≥0∞) ^ (-((ℓ : ℤ)))) (w :
    ExecutionPath ℓ) :
    (executionDistribution ℓ P hP hweight).P {w} = (2 : ℝ≥0∞) ^ (-((ℓ : ℤ))) :=
  sorry

/-- The exact-execution-path distribution of Definition 9.2.1 is a probability distribution: its
total mass is one, the source's `α = 1`. -/
theorem executionDistribution_mass (ℓ : ℕ) (P : Measure (ExecutionPath ℓ))
    (hP : IsProbabilityMeasure P) (hweight : ∀ w, P {w} = (2 : ℝ≥0∞) ^ (-((ℓ : ℤ)))) :
    (executionDistribution ℓ P hP hweight).P Set.univ = 1 :=
  sorry

section CanonicalReuse

-- Canonical anchors for Definition 9.2.1: the bundled owner, its companion API, the ambient
-- measure and probability-measure owners, and the `PMF` layer of the point-mass construction.
#check @ProbabilisticAlgorithm.ExecutionDistribution
#check @ProbabilisticAlgorithm.ExecutionDistribution.weight_apply
#check @ProbabilisticAlgorithm.ExecutionDistribution.isProbabilityMeasure_mass
#check @ProbabilisticAlgorithm.ExecutionDistribution.ofLengthWeight
#check @ProbabilisticAlgorithm.HaltsWithProbabilityOne
#check @MeasureTheory.Measure
#check @MeasureTheory.IsProbabilityMeasure
#check @PMF.ofFinset
#check @PMF.toMeasure

end CanonicalReuse

end ProbabilisticAlgorithm

end

@[expose] public section
open ProbabilityTheory

namespace AntStatements.Ch9

/-- The discrete execution distribution depends on the algorithm and its initial
state. A halting mass of one allows normalization without changing path weights. -/
noncomputable def drivenExecutionDistribution {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S)
    (h : sourceHaltingMass (sourceExactDrivenWords kind next start) = 1) :
    PMF (sourceExactDrivenWords kind next start) :=
  sourceExecLaw (sourceDrivenWordProgram kind next readOutput) start h

theorem drivenExecutionDistribution_weight {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S)
    (h : sourceHaltingMass (sourceExactDrivenWords kind next start) = 1)
    (w : sourceExactDrivenWords kind next start) :
    drivenExecutionDistribution kind next readOutput start h w =
      sourceWordWeight w.val := rfl

end AntStatements.Ch9
