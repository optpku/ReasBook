/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_6_Dice
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_7_Uniform
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3_Sums
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_2_Tuple
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_4_RandomVariableOperation

/-!
# Random variables on the two-dice sample space

Reusable owners for Example 8.3.1: the uniform probability mass function `Dice.twoDicePMF` on
`Dice.Space = Fin 6 × Fin 6`, its measure bridge to `Dice.distribution`, the coordinate random
variables `Dice.firstValue` and `Dice.secondValue`, and the sum `Dice.dieSum`. The laws of these
variables are stated with `ProbabilityTheory.rvDist` and
`ProbabilityTheory.IsUniformlyDistributed` from Definition 8.3.2. The source-facing target
`Ch8/Example_8_3_1.lean` imports this module and keeps the labeled entry.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Dice

/-- The uniform probability mass function on the two-dice sample space
`Ω = {1, …, 6} × {1, …, 6}`, i.e. `PMF.uniformOfFintype Space`. -/
noncomputable def twoDicePMF : PMF Space := PMF.uniformOfFintype Space

/-- The measure associated with `twoDicePMF` is the uniform measure `Dice.distribution` of
Example 8.1.6. -/
theorem twoDicePMF_toMeasure : twoDicePMF.toMeasure = distribution := sorry

/-- The random variable `X` taking the value `s` of the first die on the pair `(s, t)`:
`X (s, t) = s`. -/
def firstValue : Space → Fin 6 := fun p ↦ p.1

/-- The random variable `Y` taking the value `t` of the second die on the pair `(s, t)`:
`Y (s, t) = t`. -/
def secondValue : Space → Fin 6 := fun p ↦ p.2

/-- The random variable `Z = X + Y`, taking the integer value `s + t` on the pair `(s, t)`. -/
def dieSum : Space → ℤ := fun p ↦ (faceTotal p : ℤ)

/-- Value formula for `X`: `firstValue (s, t) = s`. -/
@[simp] theorem firstValue_apply (p : Space) : firstValue p = p.1 := sorry

/-- Value formula for `Y`: `secondValue (s, t) = t`. -/
@[simp] theorem secondValue_apply (p : Space) : secondValue p = p.2 := sorry

/-- Value formula for `Z`: `dieSum (s, t) = s + t`. -/
@[simp] theorem dieSum_apply (p : Space) : dieSum p = (faceTotal p : ℤ) := sorry

/-- The event `X = s` is the set of pairs `(s, 1), …, (s, 6)`, expressed here as the fiber of
the first coordinate over `s`. -/
theorem rvEvent_firstValue (s : Fin 6) :
    rvEvent firstValue s = {p : Space | p.1 = s} := sorry

/-- The event `Y = t` is the set of pairs `(1, t), …, (6, t)`, expressed here as the fiber of
the second coordinate over `t`. -/
theorem rvEvent_secondValue (t : Fin 6) :
    rvEvent secondValue t = {p : Space | p.2 = t} := sorry

/-- The probability `P[X = s]` is `6 / 36 = 1 / 6`: the first die is uniformly distributed. -/
theorem prob_eq_firstValue (s : Fin 6) :
    twoDicePMF.toMeasure (rvEvent firstValue s) = 1 / 6 := sorry

/-- The probability `P[Y = t]` is `6 / 36 = 1 / 6`: the second die is uniformly distributed. -/
theorem prob_eq_secondValue (t : Fin 6) :
    twoDicePMF.toMeasure (rvEvent secondValue t) = 1 / 6 := sorry

/-- The pair `(X, Y)`, read through `pairFamily`, is uniformly distributed over
`Ω = Fin 6 × Fin 6`. -/
theorem uniform_pairFamily : IsUniformlyDistributed (pairFamily firstValue secondValue) twoDicePMF :=
  sorry

/-- The first die `X` is uniformly distributed over `{1, …, 6}`. -/
theorem uniform_firstValue : IsUniformlyDistributed firstValue twoDicePMF := sorry

/-- The second die `Y` is uniformly distributed over `{1, …, 6}`. -/
theorem uniform_secondValue : IsUniformlyDistributed secondValue twoDicePMF := sorry

/-- The image of `Z = X + Y` is `{2, …, 12}`. -/
theorem dieSum_range (u : ℤ) : u ∈ Set.range dieSum ↔ 2 ≤ u ∧ u ≤ 12 := sorry

/-- The fiber `Z = u` is the set of pairs `(s, t)` with `s + t = u`. -/
theorem rvEvent_dieSum (u : ℤ) :
    rvEvent dieSum u = {p : Space | (faceTotal p : ℤ) = u} := sorry

/-- The fiber of `Z = u` is nonempty exactly for `2 ≤ u ≤ 12`. -/
theorem rvEvent_dieSum_nonempty (u : ℤ) :
    (rvEvent dieSum u).Nonempty ↔ 2 ≤ u ∧ u ≤ 12 := sorry

/-- The table of `P[Z = u]`: the mass is `(6 - |u - 7|) / 36` for `2 ≤ u ≤ 12` and `0`
otherwise. -/
theorem sum_mass_eq (u : ℤ) :
    (twoDicePMF.toMeasure (rvEvent dieSum u)).toReal
      = if 2 ≤ u ∧ u ≤ 12 then ((6 - |u - 7| : ℤ) : ℝ) / 36 else 0 := sorry

end Dice
