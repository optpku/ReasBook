/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_2_ExecutionPath
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_7_RunningTimeAndOutput
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The sample space of all exact execution paths (§9.1.2)

The sample space `Ω` of §9.1.2 "consists of all exact execution paths for `A` on input `x`", and
its paths have *varying* length: a run halts after some finite number of steps and takes a bit
string of that length, so the running time `Z(ω) = |ω|` is a genuinely varying quantity. The
length-indexed carrier `ExecutionPath ℓ = Fin ℓ → Bool` of Definition 9.2.2 only describes the
paths of a fixed length `ℓ`, so it cannot by itself be the sample space of §9.1.2.

This module owns the variable-length carrier `ExactPath`: a path of length `n` is a pair
`(n, λ)` with `λ : ExecutionPath n`, and its length is the actual bit-string length
`List.length λ.toList`. It feeds the §9.1.2 distribution `ExecutionDistribution ExactPath` and the
run object `RunningTimeAndOutput ExactPath V` of Definition 9.2.7, whose `Z` then reads
`Z ω = |ω|` with `|ω|` the length of the path itself.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe v

namespace ProbabilisticAlgorithm

/-- The source's sample space `Ω` of §9.1.2: *all* exact execution paths for `A` on the fixed
input `x`, of arbitrary finite length. A path is a finite bit string `λ : ExecutionPath n` of
length `n`, presented as the dependent pair `⟨n, λ⟩`. -/
structure ExactPath where
  /-- The number of steps of the path. -/
  steps : ℕ
  /-- The bit string driving the first `steps` steps of the execution. -/
  path : ExecutionPath steps

namespace ExactPath

/-- The exact paths form a measurable space (the dependent sigma type of `ExecutionPath steps`,
`Σ n, Fin n → Bool`). -/
instance : MeasurableSpace ExactPath :=
  MeasurableSpace.comap (fun ω ↦ (⟨ω.steps, ω.path⟩ : Σ n : ℕ, ExecutionPath n))
    inferInstance

/-- The source's `|ω|`: the actual length of the exact execution path `ω`, read off its bit
string (equivalently, its number of steps). -/
def length (ω : ExactPath) : ℕ := ω.path.toList.length

/-- The exact execution path of length `n` driven by the bit string `w`. -/
def ofPath {n : ℕ} (w : ExecutionPath n) : ExactPath := ⟨n, w⟩

/-- The sample space `ExactPath` is infinite, as it contains paths of every finite length. -/
instance : Infinite ExactPath :=
  Infinite.of_injective (fun n : ℕ ↦ ofPath (fun _ ↦ false))
    (fun m n h ↦ by simpa [ofPath] using congrArg ExactPath.steps h)

/-- `|⟨n, w⟩| = n`: the path length of the pair `⟨n, w⟩` is its number of steps. -/
theorem length_ofPath {n : ℕ} (w : ExecutionPath n) : (ofPath w).length = n :=
  sorry

/-- The path length of an exact execution path `ω` is the length of its bit string, the source's
`|ω|`. -/
theorem length_def (ω : ExactPath) : ω.length = ω.path.toList.length :=
  sorry

/-- The counting measure of §9.1.2 with point masses `2^{-|ω|}` on the exact paths: the
absolutely continuous measure on the dependent sum `Σ n, ExecutionPath n` with density
`2^{-n}` with respect to counting measure. This is the (unnormalized, total mass `∑_n 2^n · 2^{-n} = +∞`) source
distribution of Theorem 9.1, and its per-path weight is `2^{-|ω|}`. -/
noncomputable def countingWeight : Measure ExactPath :=
  Measure.sum fun n : ℕ ↦
    Measure.map (fun w : ExecutionPath n ↦ (⟨n, w⟩ : ExactPath))
      ((Measure.count : Measure (ExecutionPath n)).withDensity
        (fun _ ↦ (2 : ℝ≥0∞) ^ (-(n : ℤ))))

/-- Source point-mass law of the counting weight: each exact path `ω` has weight `2^{-|ω|}`. -/
theorem countingWeight_singleton (ω : ExactPath) :
    countingWeight {ω} = (2 : ℝ≥0∞) ^ (-((ω.length : ℕ) : ℤ)) :=
  sorry

/-- Fibre cardinals do enter the counting weight: the fibre `ExecutionPath n` has `2 ^ n` paths. -/
theorem card_executionPath (n : ℕ) :
    Nat.card (ExecutionPath n) = 2 ^ n :=
  sorry

/-- The counting weight does *not* normalize: with counting measure as density carrier, the
total mass is `∑_n 2^n · 2^{-n} = +∞`, whereas the source's exact-path law from Theorem 9.1 is
`∑_ω 2^{-|ω|} = 1`. A probability-measure instance for `countingWeight` is therefore false, and
must not be introduced. -/
theorem countingWeight_univ_ne_one : countingWeight Set.univ = (⊤ : ℝ≥0∞) :=
  sorry

/-- The §9.1.2 probability measure on exact paths, with the source's point masses
`P {ω} = 2^{-|ω|}`. The normalized exact-path law of Theorem 9.1 is not yet constructed in this
chapter, so this data is an explicit parameter; `exactWeightProb` requires that its point masses
be exactly the source's `2^{-|ω|}`. -/
structure exactWeightProb : Type where
  /-- The probability measure on the sample space of all exact execution paths. -/
  P : Measure ExactPath
  /-- The source's normalization `∑_ω 2^{-|ω|} = 1` (Theorem 9.1). -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The source's point-mass law `P {ω} = 2^{-|ω|}` for each exact path `ω`. -/
  weight : ∀ ω, P {ω} = (2 : ℝ≥0∞) ^ (-((ω.length : ℕ) : ℤ))

namespace exactWeightProb

/-- The probability measure carried by an exact-path weight law. -/
def measure (W : exactWeightProb) : Measure ExactPath := W.P

/-- Spec companion: the carrier measure of `W` is a probability measure. -/
theorem measure_isProbabilityMeasure (W : exactWeightProb) :
    IsProbabilityMeasure W.measure :=
  W.isProbabilityMeasure

/-- Spec companion: the point-mass law of the carrier measure is the source's `2^{-|ω|}`. -/
theorem measure_singleton (W : exactWeightProb) (ω : ExactPath) :
    W.measure {ω} = (2 : ℝ≥0∞) ^ (-((ω.length : ℕ) : ℤ)) :=
  W.weight ω

end exactWeightProb

/-- The §9.1.2 execution distribution on the sample space of all exact execution paths: the
counting weight with point masses `P {ω} = 2^{-|ω|}`, together with the path length `|·|`. This is
the distribution used by Definition 9.2.6 to define `Z(ω) := |ω|`. -/
noncomputable def exactDistribution (W : exactWeightProb) : ExecutionDistribution ExactPath :=
  ExecutionDistribution.ofLengthWeight length W.P W.isProbabilityMeasure W.weight

/-- The §9.1.2 execution distribution on exact paths reads off the same point masses:
`D.P {ω} = 2^{-|ω|}`. -/
theorem exactDistribution_weight (W : exactWeightProb) (ω : ExactPath) :
    (exactDistribution W).P {ω} = (2 : ℝ≥0∞) ^ (-((length ω : ℤ))) :=
  sorry

end ExactPath

open ExactPath

/-- The running time `Z` and output `Y` of the item on the sample space `Ω` of all exact
execution paths of `A` on the fixed input `x`, where `Z(ω) := |ω|` is the length of the path and
`Y : ExactPath → V` records, for each exact path `ω`, the output produced by `A` on `x` when `ω`
drives its execution. The execution distribution is the §9.1.2 exact-path distribution with
point masses `P {ω} = 2^{-|ω|}`. -/
noncomputable def exactRunningTimeAndOutput (V : Type v) [MeasurableSpace V] (W : exactWeightProb)
    (Y : ExactPath → V) : RunningTimeAndOutput ExactPath V :=
  RunningTimeAndOutput.ofDistribution (exactDistribution W) Y

/-- The running time `Z(ω) := |ω|` is the length of the exact execution path
`ω`, not a constant depending on an ambient path length. -/
theorem exactRunningTimeAndOutput_Z (V : Type v) [MeasurableSpace V] (W : exactWeightProb)
    (Y : ExactPath → V) (ω : ExactPath) : (exactRunningTimeAndOutput V W Y).Z ω = ω.length :=
  sorry

/-- The output random variable `Y(ω)` is the output produced by `A` on the fixed
input `x` when the exact execution path `ω` drives the execution, i.e. the supplied map `Y`. -/
theorem exactRunningTimeAndOutput_Y (V : Type v) [MeasurableSpace V] (W : exactWeightProb)
    (Y : ExactPath → V) : (exactRunningTimeAndOutput V W Y).Y = Y :=
  sorry

/-- The running time of the exact-path run lies under the §9.1.2 exact-path measure (the
measure of the distribution bundled in `exactRunningTimeAndOutput`), so `E[Z]` is taken with
respect to the same probability distribution that defines `Z`. -/
theorem exactRunningTimeAndOutput_measure (V : Type v) [MeasurableSpace V] (W : exactWeightProb)
    (Y : ExactPath → V) : (exactRunningTimeAndOutput V W Y).distribution.P = (exactDistribution W).P :=
  sorry

/-- Length-`ℓ` paths embed as exact paths: the fixed-length carrier `ExecutionPath ℓ` of
Definition 9.2.2 is the fibre over `ℓ` of the sample space `ExactPath`. -/
def embedPath {ℓ : ℕ} (w : ExecutionPath ℓ) : ExactPath := ofPath w

/-- The embedded length-`ℓ` path has length `ℓ`, so the fixed-length carrier is the
length-`ℓ` specialization of the sample space. -/
theorem embedPath_length {ℓ : ℕ} (w : ExecutionPath ℓ) : (embedPath w).length = ℓ :=
  sorry

end ProbabilisticAlgorithm

end
