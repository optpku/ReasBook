/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_1_DiceRandomVariables

/-!
# Example 8.3.1

Two dice are modelled by the uniform distribution on `Ω = {1, …, 6} × {1, …, 6}`. The random
variable `X` gives the first die, `Y` the second die, and `Z = X + Y` the sum. Each of `X` and `Y`
is uniformly distributed; the pair `(X, Y)` is uniformly distributed over `Ω`; the image of `Z`
is `{2, …, 12}`, and `P[Z = u] = (6 - |u - 7|) / 36` for `u` in that range and `0` otherwise.
The reusable owners live in `Ch8/Example_8_3_1_DiceRandomVariables.lean`.
-/

open MeasureTheory ProbabilityTheory Dice
open scoped ENNReal

@[expose] public section

namespace Dice

/-- Example 8.3.1 (1): each atom `(s, t)` has mass `1 / 36`, so the event `X = s` has probability
`6 / 36 = 1 / 6`. -/
theorem twoDice_firstValue_mass (s : Fin 6) :
    twoDicePMF.toMeasure (rvEvent firstValue s) = 1 / 6 := sorry

/-- Example 8.3.1 (1): the event `Y = t` has probability `6 / 36 = 1 / 6`. -/
theorem twoDice_secondValue_mass (t : Fin 6) :
    twoDicePMF.toMeasure (rvEvent secondValue t) = 1 / 6 := sorry

/-- Example 8.3.1 (2): `X` is uniformly distributed over `{1, …, 6}`. -/
theorem twoDice_firstValue_uniform : IsUniformlyDistributed firstValue twoDicePMF := sorry

/-- Example 8.3.1 (2): `Y` is uniformly distributed over `{1, …, 6}`. -/
theorem twoDice_secondValue_uniform : IsUniformlyDistributed secondValue twoDicePMF := sorry

/-- Example 8.3.1 (2): the pair `(X, Y)` is uniformly distributed over `Ω`. -/
theorem twoDice_pair_uniform :
    IsUniformlyDistributed (pairFamily firstValue secondValue) twoDicePMF := sorry

/-- Example 8.3.1 (3): the image of `Z = X + Y` is `{2, …, 12}`. -/
theorem twoDice_dieSum_range (u : ℤ) :
    u ∈ Set.range dieSum ↔ 2 ≤ u ∧ u ≤ 12 := sorry

/-- Example 8.3.1 (3): the distribution table of `Z = X + Y`, namely
`P[Z = u] = (6 - |u - 7|) / 36` for `u ∈ {2, …, 12}` and `0` otherwise. -/
theorem twoDice_sum_mass_eq (u : ℤ) :
    (twoDicePMF.toMeasure (rvEvent dieSum u)).toReal
      = if 2 ≤ u ∧ u ≤ 12 then ((6 - |u - 7| : ℤ) : ℝ) / 36 else 0 := sorry

end Dice
