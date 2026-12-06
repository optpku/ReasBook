/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_2_2
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Example 3.2.4: expansions of `x ^ 3 - 2 * x ^ 2 + x - 3`

Example 3.2.4. With `f x = x ^ 3 - 2 * x ^ 2 + x - 3` (the source's `f x`),
the source writes `f x = x ^ 3 + O(x ^ 2)`, where the
anonymous function is `g x = -2 * x ^ 2 + x - 3`, and also `f x = x ^ 3 - (2 + o(1)) * x ^ 2`,
where the anonymous function is `g x = -1 / x + 3 / x ^ 2`. The latter `g` is only defined for
`x > 0`, which is acceptable because statements are read asymptotically as `x → ∞`.

The canonical owner of `O` and `o` is mathlib's `Asymptotics.IsBigO` and
`Asymptotics.IsLittleO`, written `u =O[atTop] v` and `u =o[atTop] v` here. The `+ O(x ^ 2)` and
`- (2 + o(1)) * x ^ 2` readings are formalized as the residue `f x - x ^ 3` (respectively
`f x - (x ^ 3 - 2 * x ^ 2)`) being `=O[atTop]` of `x ^ 2` (respectively `=o[atTop]` of `x ^ 2`),
with the source's anonymous functions kept as explicit named functions `example3_2_4Residue` and
`example3_2_4PositiveTail` (the latter extended by `0` off the positive domain).
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- The source function `f x = x ^ 3 - 2 * x ^ 2 + x - 3` of Example 3.2.4, with its polynomial
data made explicit. -/
def example3_2_4F (x : ℝ) : ℝ := x ^ 3 - 2 * x ^ 2 + x - 3

/-- Unfolding of `example3_2_4F`. -/
theorem example3_2_4F_def (x : ℝ) : example3_2_4F x = x ^ 3 - 2 * x ^ 2 + x - 3 :=
  sorry

/-- The first anonymous function `g x = -2 * x ^ 2 + x - 3` of Example 3.2.4, the residual polynomial
appearing in the decomposition `f x = x ^ 3 + g x`. -/
def example3_2_4Residue (x : ℝ) : ℝ := -2 * x ^ 2 + x - 3

/-- Unfolding of `example3_2_4Residue`. -/
theorem example3_2_4Residue_def (x : ℝ) : example3_2_4Residue x = -2 * x ^ 2 + x - 3 :=
  sorry

/-- The second anonymous function `g x = -1 / x + 3 / x ^ 2` of Example 3.2.4, the scaled residue
whose product `-g x * x ^ 2` recovers `x - 3`; extended by `0`
on `x ≤ 0` so that it is a total function on `ℝ`. -/
noncomputable def example3_2_4PositiveTail (x : ℝ) : ℝ := if 0 < x then -1 / x + 3 / x ^ 2 else 0

/-- On the source's domain `x > 0`, the total function `example3_2_4PositiveTail` agrees with
the source formula `-1 / x + 3 / x ^ 2`; this is a helper for `example3_2_4_scaledResidue_spec`. -/
theorem example3_2_4PositiveTail_spec (x : ℝ) (hx : 0 < x) :
    example3_2_4PositiveTail x = -1 / x + 3 / x ^ 2 :=
  sorry

/-- Off the source's domain `x ≤ 0`, the total function `example3_2_4PositiveTail` vanishes; a helper
tracking the explicit totalization used in the asymptotic statements. -/
theorem example3_2_4PositiveTail_eq_zero (x : ℝ) (hx : x ≤ 0) :
    example3_2_4PositiveTail x = 0 :=
  sorry

/-- Example 3.2.4 (1): the first expansion of the source, the decomposition
`f x = x ^ 3 + g x` where the anonymous function `g` is `example3_2_4Residue`, giving the
source's `f x = x ^ 3 + O(x ^ 2)`. -/
theorem example3_2_4_first_expansion (x : ℝ) :
    example3_2_4F x = x ^ 3 + example3_2_4Residue x :=
  sorry

/-- Example 3.2.4 (2): the residue big-O claim of the source, the anonymous function
`g x = -2 * x ^ 2 + x - 3` satisfies `g x = O(x ^ 2)` as `x → ∞`. -/
theorem example3_2_4_residue_isBigO_sq :
    example3_2_4Residue =O[atTop] (fun x : ℝ ↦ x ^ 2) :=
  sorry

/-- Example 3.2.4 (3): on the source's domain `x > 0`, the scaled residue
`-example3_2_4PositiveTail x * x ^ 2` equals `x - 3`, which is exactly the source decomposition
`f x = x ^ 3 - 2 * x ^ 2 + x - 3`. -/
theorem example3_2_4_scaledResidue_spec (x : ℝ) (hx : 0 < x) :
    -example3_2_4PositiveTail x * x ^ 2 = x - 3 :=
  sorry

/-- The little-o correction is the original tail function, which is defined on x > 0. -/
theorem example3_2_4_second_expansion (x : ℝ) (hx : 0 < x) :
    example3_2_4F x = x ^ 3 - (2 + example3_2_4PositiveTail x) * x ^ 2 :=
  sorry

/-- Example 3.2.4 (5): the little-o claim of the source, the anonymous function
`g x = -1 / x + 3 / x ^ 2`, read as the zero extension
`example3_2_4PositiveTail`, satisfies `g = o(1)` as `x → ∞`; the fact that the source formula is
only defined for `x > 0` is harmless for this asymptotic reading. -/
theorem example3_2_4_positiveTail_isLittleO_one :
    example3_2_4PositiveTail =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  sorry

/-- Canonical scalar-limit companion to `example3_2_4_positiveTail_isLittleO_one`: the source's
`g = o(1)` is equivalently `g x → 0` as `x → ∞`. -/
theorem example3_2_4_positiveTail_tendsto_zero : Tendsto example3_2_4PositiveTail atTop (nhds 0) :=
  sorry

/-- Example 3.2.4 (6): the second-order residue `f x - (x ^ 3 - 2 * x ^ 2)` is `=o[atTop]` of
`x ^ 2`, the remainder form of the source's `f x = x ^ 3 - (2 + o(1)) * x ^ 2`. -/
theorem example3_2_4_secondOrder_remainder :
    (fun x : ℝ ↦ example3_2_4F x - (x ^ 3 - 2 * x ^ 2)) =o[atTop] (fun x : ℝ ↦ x ^ 2) :=
  sorry

/-- The first-order residue `f x - x ^ 3` is `=O[atTop]` of `x ^ 2`, the residue form of the
source's `f x = x ^ 3 + O(x ^ 2)`. -/
theorem example3_2_4_firstOrder_remainder :
    (fun x : ℝ ↦ example3_2_4F x - x ^ 3) =O[atTop] (fun x : ℝ ↦ x ^ 2) :=
  sorry

end

end Asymptotics
