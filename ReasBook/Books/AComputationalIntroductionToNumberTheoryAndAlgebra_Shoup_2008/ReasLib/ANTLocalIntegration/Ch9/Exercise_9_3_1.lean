/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_3_1_UniformOutput

/-!
# Exercise 9.3.1: no strictly bounded uniform generator for non-powers of two

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 305.




The mathematical heart is the model of a probabilistic algorithm with *strictly bounded* running
time from Example 9.1: a bound `ℓ` such that every execution path of length `ℓ` is complete, in
which case — the source says — the computation "can much more simply be modeled by working with
the uniform distribution on execution paths of length `ℓ`". Definition 9.2.2 names those
execution paths `ExecutionPath ℓ = Fin ℓ → Bool`. In that model the output is a function
`Y` of the execution path and the output distribution is the pushforward `outputLaw Y` of the
uniform path measure along `Y`; "uniform on `{0, …, m - 1}`" is `HasUniformOutput Y`, where
`{0, …, m - 1}` is mathlib's `Fin m`.

The reusable objects — `pathMeasure`, `outputLaw`, `HasUniformOutput` and the exact uniform
fiber-count characterization `HasUniformFiberCount` — are owned by the directly importable
foundation module `Ch9.Exercise_9_3_1_UniformOutput`. This file keeps the labeled source-facing
entry of Exercise 9.3.1: the impossibility claim.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

@[expose] public section

namespace ProbabilisticAlgorithm

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 305.



 -/
theorem Exercise_9_3_1_no_uniform_strictlyBounded {ℓ m : ℕ} [NeZero m]
    {Y : ExecutionPath ℓ → Fin m} (hm : ¬ ∃ k, m = 2 ^ k) (hY : HasUniformOutput Y) :
    False :=
  not_exists_pow_two_of_hasUniformOutput hm hY

end ProbabilisticAlgorithm

end
