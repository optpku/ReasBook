/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_6_Dice
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_7_Uniform

/-!
# Example 8.1.7 — the two-dice distribution as a product distribution

The probability distribution `P` of the two-dice experiment (Example 8.1.6) can be viewed as
the product distribution `P₁²`, where `P₁` is the uniform distribution on `{1, …, 6}`. In Lean
the sample space owner is `Dice.Space = Fin 6 × Fin 6`, the factor owner is the single-die
uniform measure `Dice.oneDie : Measure (Fin 6)`, and the product-distribution owner is
mathlib's `Measure.prod`. The source-facing identification is the measure equality
`Dice.distribution = Dice.oneDie.prod Dice.oneDie`; its value readings are the companion
lemmas `Dice.distribution_apply_prod` and `Dice.prod_apply_singleton`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace Dice

/-- Example 8.1.7: the probability distribution `P` of Example 8.1.6 can be viewed as `P₁²`,
where `P₁` is the uniform distribution on `{1, …, 6}`. At the binary-product level this is the
measure equality `P = P₁ ⊗ P₁` between the uniform distribution on `Ω₁ × Ω₂` and the product
of the single-die uniform distribution `Dice.oneDie` with itself. -/
theorem distribution_eq_prod : distribution = oneDie.prod oneDie := sorry

/-- The product-distribution reading of Example 8.1.7: the probability of the rectangle
`A ×ˢ B ⊆ Ω₁ × Ω₂` is the product `P₁(A) * P₁(B)` of the factor probabilities. -/
theorem distribution_apply_prod (A B : Set (Fin 6)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    distribution (A ×ˢ B) = oneDie A * oneDie B := sorry

/-- The point-mass reading of Example 8.1.7: the product distribution `P₁²` assigns
probability `1/36` to each of the `36 = 6 · 6` outcomes `(i, j) ∈ Ω₁ × Ω₂`. -/
theorem prod_apply_singleton (i j : Fin 6) : (oneDie.prod oneDie) {(i, j)} = 1 / 36 := sorry

/-! The canonical mathlib owners reused by this item:
* `uniformOn` is the uniform (counting) probability measure on a finite set.
* `uniformOn_apply_finset` gives its value on finite events.
* `Measure.prod` and `Measure.prod_prod` own the product distribution and its rectangle values.
* `uniformOn_pi` is the canonical iterated-product uniform statement, the `n`-fold analogue
  of the binary identification formalized here. -/
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.uniformOn_apply_finset
#check @MeasureTheory.Measure.prod
#check @MeasureTheory.Measure.prod_prod
#check @ProbabilityTheory.uniformOn_pi

end Dice
