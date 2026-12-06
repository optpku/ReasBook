/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_1_7
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Fin.Embedding

/-!
# Example 8.1.9: a zero-extension of the uniform distribution

The source considers the probability distribution `P` on `{1, 2, 3, 4}` assigning probability
`1/3` to `1`, `2`, `3` and probability `0` to `4`, and observes that `P` is *essentially* the
uniform distribution on `{1, 2, 3}`. Here `Fin 4` indexes the source sample points by
`0 ↦ 1`, `1 ↦ 2`, `2 ↦ 3`, `3 ↦ 4`, so the faithful carrier of the uniform law is the finset
`{0, 1, 2}` inside the common sample space `Fin 4`.

"Essentially" is the project owner `PMF.EssentiallyEqual` (Definition 8.1.7), equality of the
restrictions of the two distributions to their supports. This is weaker than pointwise equality on
`Fin 4` (`P 3 = 0`, while the uniform law gives `1/3` at `3`), so the main statement must not be
replaced by a PMF equality.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace PMF

/-- The source distribution `P` on `{1, 2, 3, 4}` (indexed by `Fin 4`), assigning mass `1/3` to
`0`, `1`, `2` and mass `0` to `3`. -/
noncomputable def exampleMass : PMF (Fin 4) :=
  ofFinset (fun i : Fin 4 ↦ if i.val < 3 then (1 / 3 : ℝ≥0∞) else 0) Finset.univ
    (by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const, nsmul_eq_mul]
      norm_num [Finset.card_univ]
      rw [show ((Finset.univ.filter fun x : Fin 4 ↦ x.val < 3).card : ℕ) = 3 by decide]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
    (by simp)

/-- The explicit mass function of `exampleMass`: mass `1/3` at the indices `0`, `1`, `2` and mass
`0` at `3`. -/
@[simp]
theorem exampleMass_apply (i : Fin 4) :
    exampleMass i = if i.val < 3 then (1 / 3 : ℝ≥0∞) else 0 :=
  sorry

/-- Example 8.1.9 (1): the source distribution `P` assigns probability `1/3` to each of the sample
points `1`, `2`, `3` (the indices `0`, `1`, `2` of `Fin 4`). -/
theorem exampleMass_apply_of_lt {i : Fin 4} (h : i.val < 3) :
    exampleMass i = (1 / 3 : ℝ≥0∞) :=
  sorry

/-- Example 8.1.9 (2): the source distribution `P` assigns probability `0` to the sample point `4`
(the index `3` of `Fin 4`). -/
theorem exampleMass_apply_three : exampleMass 3 = 0 :=
  sorry

/-- The support of `exampleMass` is exactly `{0, 1, 2}`, the source set `{1, 2, 3}`; the point `4`
carries no mass. -/
@[simp]
theorem support_exampleMass :
    exampleMass.support = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) :=
  sorry

/-- The uniform distribution on `{1, 2, 3}` (the finset `{0, 1, 2}` inside `Fin 4`), as a
probability mass function on the common sample space `Fin 4`. -/
noncomputable def exampleUniform : PMF (Fin 4) :=
  uniformOfFinset ({0, 1, 2} : Finset (Fin 4)) (by decide)

/-- The uniform law `exampleUniform` assigns mass `1/3` to each of `0`, `1`, `2`. -/
theorem exampleUniform_apply_of_mem {i : Fin 4} (h : i ∈ ({0, 1, 2} : Finset (Fin 4))) :
    exampleUniform i = (1 / 3 : ℝ≥0∞) :=
  sorry

/-- Example 8.1.9: the source distribution `P`, which gives mass `1/3` to `1`, `2`, `3` and mass
`0` to `4`, is essentially the uniform distribution on `{1, 2, 3}`; both distributions have the
same support and the same mass `1/3` at every point of it. -/
theorem essentiallyEqual_exampleUniform :
    exampleMass.EssentiallyEqual exampleUniform :=
  sorry

/-- The actual law on four outcomes is essentially the uniform law on three outcomes, under
the inclusion which identifies their first three labels. -/
theorem essentiallyEqual_exampleUniform_three :
    exampleMass.EssentiallyEqualIn (Function.Embedding.refl (Fin 4))
      (Fin.castLEEmb (by decide : 3 ≤ 4)) (PMF.uniformOfFintype (Fin 3)) := by sorry

end PMF
