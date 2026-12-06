/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_7_Uniform
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.Uniform

/-!
# Example 8.1.1: rolling a fair die

`Example 8.1.1` of the source describes the experiment of rolling a fair die: the sample space
is `Ω = {1, 2, 3, 4, 5, 6}` and the distribution assigns `P(ω) = 1/6` to every outcome `ω ∈ Ω`.
The die space is `Fin 6` and the distribution is the uniform law `Dice.oneDie = uniformOn Set.univ`
already owned by `Ch8.Example_8_1_7_Uniform`; this file records the point mass, the total mass,
and the uniformity naming as facts about that canonical distribution.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace Dice

/-- `Example 8.1.1`: the fair-die distribution assigns probability `1/6` to each outcome
`ω : Fin 6`, so that `P(ω) = 1/6` for every `ω ∈ Ω`. -/
theorem oneDie_mass (ω : Fin 6) : oneDie {ω} = 1 / 6 := sorry

/-- `Example 8.1.1`: the fair-die distribution is normalized, `P(Ω) = 1`, hence is a probability
distribution on the die sample space. -/
theorem oneDie_total_mass : oneDie (Set.univ : Set (Fin 6)) = 1 := sorry

/-- `Example 8.1.1`: setting `P(ω) = 1/6` on the die space `Ω = Fin 6` gives the uniform
distribution, `oneDie = uniformOn Set.univ`. -/
theorem oneDie_isUniform : ProbabilityTheory.IsUniform oneDie := sorry

end Dice

/- The canonical reuse behind `Example 8.1.1`: the general uniform law, its probability instance,
and the concrete fair-die distribution `Dice.oneDie` on `Fin 6`. -/
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.IsUniform
#check @ProbabilityTheory.IsUniform.spec
#check @ProbabilityTheory.uniformOn_univ_singleton
#check @Dice.oneDie
#check @Dice.isProbabilityMeasure_oneDie
