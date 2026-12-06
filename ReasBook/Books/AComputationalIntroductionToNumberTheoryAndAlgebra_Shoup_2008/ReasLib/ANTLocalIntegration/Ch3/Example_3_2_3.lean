/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Example 3.2.3: `100 * x ^ 2` is little-o of `x ^ 3`

With `f x = 100 * x ^ 2` and `g x = x ^ 3`, the source asserts `f = o(g)`, i.e. `f` is
little-o of `g` as `x → ∞`. The canonical owner of `o` is mathlib's `Asymptotics.IsLittleO`,
written `f =o[atTop] g`; the ratio reading `f x / g x → 0` is the specialization to `atTop` of
the chapter's `Asymptotics.isLittleO_atTop_iff_tendsto_div`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Example 3.2.3 (1): for `f x = 100 * x ^ 2` and `g x = x ^ 3`, one has `f =o[atTop] g`, the
canonical form of the source's `f = o(g)`. -/
theorem example_isLittleO_one_hundred_mul_sq_cube :
    (fun x : ℝ ↦ 100 * x ^ 2) =o[atTop] (fun x : ℝ ↦ x ^ 3) :=
  sorry

/-- Example 3.2.3 (2): the ratio form of the source's `f = o(g)`, namely
`(100 * x ^ 2) / x ^ 3 → 0` as `x → ∞`. -/
theorem example_tendsto_div :
    Filter.Tendsto (fun x : ℝ ↦ (100 * x ^ 2) / x ^ 3) atTop (nhds 0) :=
  sorry

end

end Asymptotics
