/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_3_1_StrictBounded
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_2_ExecutionPath
public import Mathlib.Probability.Distributions.Uniform

/-!
# Uniform outputs of strictly bounded computations

Exercise 9.4 of the source (Chapter 9, §9.2) asks to prove that if `m` is not a power of `2`, no
probabilistic algorithm with strictly bounded running time has output distribution uniform on
`{0, …, m - 1}`. Example 9.1 models a strictly bounded computation of bound `ℓ` by the uniform
distribution on the execution paths `ExecutionPath ℓ = Fin ℓ → Bool`; the output is a function `Y`
of the path and its law is the pushforward of the uniform path measure along `Y`.

This module owns the reusable probability data and the exact fiber-count characterization of a
uniform output law, together with the impossibility core. The data `pathMeasure`, `outputLaw` and
`Y` are explicit; only the `Prop`-valued uniformity and cardinality laws are deferred.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/- The uniform path measure of a computation whose running time is strictly bounded by `ℓ`:
the uniform distribution on the finitely many execution paths
`ExecutionPath ℓ = Fin ℓ → Bool`. -/
#check @ProbabilisticAlgorithm.pathMeasure

/- The output law of a strictly bounded computation: the distribution of the output `Y` under
the uniform path measure, i.e. the pushforward of `pathMeasure ℓ` along `Y`. -/
#check @ProbabilisticAlgorithm.outputLaw

/- The output of a strictly bounded computation with bound `ℓ` and output in `{0, …, m - 1}` is
uniformly distributed: its output law `outputLaw Y` is the uniform distribution on `Fin m`. -/
#check @ProbabilisticAlgorithm.HasUniformOutput

/-- Each output value of a strictly bounded computation of bound `ℓ` is attained by exactly
`2 ^ ℓ` execution paths: the exact finite fiber-count form of a uniform output law. -/
def HasUniformFiberCount {ℓ m : ℕ} [NeZero m] (Y : ExecutionPath ℓ → Fin m) : Prop :=
  ∀ i : Fin m, Fintype.card {w : ExecutionPath ℓ // Y w = i} = 2 ^ ℓ

/-- The uniform path measure assigns to a single execution path `w` the weight `(2 ^ ℓ)⁻¹`:
there are `2 ^ ℓ` execution paths of length `ℓ`, each equally likely. -/
theorem pathMeasure_singleton_uniformOutput (ℓ : ℕ) (w : ExecutionPath ℓ) :
    pathMeasure ℓ {w} = ((2 : ℝ≥0∞) ^ ℓ)⁻¹ :=
  sorry

/-- The uniform path measure is a probability measure. -/
theorem isProbabilityMeasure_pathMeasure_uniformOutput (ℓ : ℕ) : IsProbabilityMeasure (pathMeasure ℓ) :=
  sorry

/-- The mass of the fiber of `i` under the uniform path measure is its cardinality times the
weight `(2 ^ ℓ)⁻¹` of a single path. -/
theorem pathMeasure_fiber {ℓ m : ℕ} [NeZero m] (Y : ExecutionPath ℓ → Fin m) (i : Fin m) :
    pathMeasure ℓ {w | Y w = i} =
      (Fintype.card {w : ExecutionPath ℓ // Y w = i} : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ ℓ)⁻¹ :=
  sorry

/-- The mass of the output fiber equals the mass of the corresponding path fiber, since
`outputLaw Y = (pathMeasure ℓ).map Y`. -/
theorem outputLaw_singleton_eq_pathMeasure_fiber {ℓ m : ℕ} [NeZero m]
    (Y : ExecutionPath ℓ → Fin m) (i : Fin m) :
    outputLaw Y {i} = pathMeasure ℓ {w | Y w = i} :=
  sorry

/-- Bridge to the per-value form of uniformity: the output law is uniform exactly when every value
`i : Fin m` has equal probability `(m : ℝ≥0∞)⁻¹` under the output law. -/
theorem hasUniformOutput_iff_apply_uniformOutput {ℓ m : ℕ} [NeZero m] (Y : ExecutionPath ℓ → Fin m) :
    HasUniformOutput Y ↔ ∀ i : Fin m, outputLaw Y {i} = (m : ℝ≥0∞)⁻¹ :=
  sorry

/-- The output law is uniform exactly when every output value is attained by exactly `2 ^ ℓ`
execution paths; this is the counting form of uniformity used for the impossibility argument. -/
theorem uniformOutput_iff_fiberCount {ℓ m : ℕ} [NeZero m] (Y : ExecutionPath ℓ → Fin m) :
    HasUniformOutput Y ↔ HasUniformFiberCount Y :=
  sorry

/-- Core impossibility: a uniform output law of a strictly bounded computation is incompatible
with `m` not being a power of `2`. -/
theorem not_exists_pow_two_of_hasUniformOutput {ℓ m : ℕ} [NeZero m]
    {Y : ExecutionPath ℓ → Fin m} (hm : ¬ ∃ k, m = 2 ^ k) (hY : HasUniformOutput Y) :
    False :=
  sorry

end ProbabilisticAlgorithm

end
