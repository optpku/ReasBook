/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_2_ExecutionPath
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Example_9_2_2_StrictlyBounded
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_2_1_HaltsAlmostSurely
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_3_1_StrictBounded

/-!
# Example 9.2.2: strictly bounded running time and halting with probability 1

The source says that an algorithm `A` on input `x` has running time strictly bounded by `ℓ`
when every execution path of length `ℓ` is complete; in that case `A` halts with probability `1`
on `x`, and the computation may be modeled by the uniform distribution on the execution paths of
length `ℓ`. The predicate `StrictlyBounded` and the halting event `pathComplete` are owned by
`Ch9.Example_9_2_2_StrictlyBounded`; the uniform path model of the last sentence is the existing
owner `pathMeasure ℓ`, and `outputLaw Y` is its pushforward along a path statistic `Y`. This file
records the halting consequence and that pushforward, without claiming that outputs are uniform.
-/

open MeasureTheory

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- Example 9.2.2 (1): if `A`'s running time on input `x` is strictly bounded by `ℓ`, then `A`
halts with probability `1` on input `x`. The halting event is the set of execution paths of
length `ℓ` along which the algorithm executes a halt instruction, and the distribution is the
uniform distribution on execution paths of length `ℓ` (`pathMeasure ℓ`). -/
theorem strictlyBounded_haltsWithProbabilityOne {X : Type u} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X} {ℓ : ℕ}
    (h : StrictlyBounded State inst next start ℓ) :
    HaltsWithProbabilityOne (pathMeasure ℓ) (pathComplete State inst next start ℓ) :=
  sorry

/-- Definitional support for `strictlyBounded_haltsWithProbabilityOne`: the halting event of a
strictly bounded computation is the whole set of length-`ℓ` execution paths. This is an
unfolding of `StrictlyBounded` together with `pathComplete`, not an independent source clause. -/
theorem strictlyBounded_pathComplete_eq_univ {X : Type u} {State : Set X}
    {inst : X → InstrLabel} {next : Bool → X → X} {start : X} {ℓ : ℕ}
    (h : StrictlyBounded State inst next start ℓ) :
    pathComplete State inst next start ℓ = Set.univ :=
  sorry

/-- Example 9.2.2 (2): the computation on input `x` is modeled by the uniform distribution on
execution paths of length `ℓ`; the observation law attached to a path statistic `Y` is therefore
the pushforward of the uniform path law `pathMeasure ℓ`. -/
theorem outputLaw_def {ℓ : ℕ} {α : Type u} [MeasurableSpace α]
    (Y : ExecutionPath ℓ → α) :
    outputLaw Y = (pathMeasure ℓ).map Y :=
  sorry

end ProbabilisticAlgorithm

end
