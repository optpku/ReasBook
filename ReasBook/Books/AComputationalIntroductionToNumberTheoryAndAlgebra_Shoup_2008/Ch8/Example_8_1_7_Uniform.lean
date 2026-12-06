/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.UniformOn

/-!
# The single-die uniform distribution

The factor measure of the two-dice experiment: `Dice.oneDie` is the uniform distribution
`P₁` on the single-die sample space `{1, …, 6}` (`Fin 6`). Together with the two-dice sample
space `Dice.Space = Fin 6 × Fin 6` of `Ch8/Example_8_1_6_Dice.lean`, it is the reusable
primitive behind the identification of the two-dice distribution with the product
distribution `P₁²` of Example 8.1.7. A probability-measure instance and a value lemma expose
its meaning; later Chapter 8 items in the dice family may import this module directly.
-/

open MeasureTheory ProbabilityTheory Finset

@[expose] public section

namespace Dice

/-- The uniform distribution `P₁` on the single-die sample space `{1, …, 6}` (`Fin 6`),
`P₁ = uniformOn Set.univ`. It is the factor measure of the two-dice experiment, whose
distribution on `Ω₁ × Ω₂` is the product distribution `P₁²`. -/
noncomputable def oneDie : Measure (Fin 6) := uniformOn (Set.univ : Set (Fin 6))

/-- The single-die uniform distribution `P₁` is a probability measure. -/
instance isProbabilityMeasure_oneDie : IsProbabilityMeasure oneDie :=
  instIsProbabilityMeasure_uniformOn_univ

/-- The uniform distribution `P₁` evaluated on the event `s` is the ratio `#s / #Ω₁` of the
cardinality of `s` to the cardinality `#Ω₁ = 6` of the single-die sample space. -/
theorem oneDie_apply (s : Set (Fin 6)) : oneDie s = s.ncard / 6 := sorry

/-- The value of `P₁` on a finite event `s`, read through Finset cardinalities. -/
theorem oneDie_apply_finset (s : Finset (Fin 6)) : oneDie (s : Set (Fin 6)) = s.card / 6 := sorry

end Dice
