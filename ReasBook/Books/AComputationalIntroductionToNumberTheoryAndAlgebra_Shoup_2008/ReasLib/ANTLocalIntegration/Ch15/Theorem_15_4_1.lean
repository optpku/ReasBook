/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_2_2_SmoothCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Theorem_15_4_1_SmoothDensity
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Theorem 15.4.1: better smoothness density estimate

The source's Theorem 15.7 (supplied here as entry `Theorem 15.4.1`): suppose `y` is a real-valued
function of `x` with `y = Ω((log x) ^ (1 + ε))` for some `ε > 0`, and suppose that
`u x = log x / log (y x)` tends to infinity as `x → ∞`. Then the smoothness count satisfies
`Ψ(y x, x) = x · exp((-1 + o(1)) u log u)`.

The labeled theorem states the displayed estimate directly, producing the source's `o(1)` term as
an error family `delta` with `delta =o[atTop] 1` placed inside the exponent, rather than as an
arbitrary multiplicative envelope. The auxiliary definitions `smoothDensityRatio`,
`smoothDensityExponent`, and `smoothDensityMainTerm` own the source quantities `u`, `u log u`, and
`x · exp(-(u log u))`; they live in the sibling module `Ch15.Theorem_15_4_1_SmoothDensity`.
-/

public section

open Asymptotics Filter

namespace Ch15

/-- Theorem 15.4.1: let `y : ℝ → ℝ` be a function of `x` with
`y = Ω((log x) ^ (1 + ε))` for some `ε > 0`, i.e.
`Asymptotics.IsBigOmega atTop y (fun x ↦ Real.log x ^ (1 + ε))`, and let
`u x = log x / log (y x)` tend to infinity as `x → ∞`. Then the smoothness count satisfies
`Ψ(y x, x) = x · exp((-1 + o(1)) u log u)`, where `Ψ(y, N)` is `Ch15.smoothCount y N` and
the `o(1)` sits inside the exponent multiplying `u log u`: there is an error family
`delta =o[atTop] 1` such that eventually
`Ψ(y x, x) = x · exp(-(u log u)) · exp(delta x · u log u)`.

The source PDF numbers this result Theorem 15.7. The argument `x` of `Ψ(y, x)` is the integer
part `⌊x⌋₊`, and the smoothness bound is `⌊y x⌋₊`, the source's integer-valued `y`. The tail
`hlog` makes the logarithm and the ratio `u` legitimate, while `hyFloor` keeps the smoothness bound
unbounded. -/
theorem smoothDensityEstimate (y : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hOmega : Asymptotics.IsBigOmega atTop y (fun x ↦ Real.log x ^ (1 + ε)))
    (hu : Tendsto (smoothDensityRatio y) atTop atTop) :
    ∃ delta : ℝ → ℝ, delta =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ∀ᶠ x in atTop,
        (smoothCount ⌊y x⌋₊ ⌊x⌋₊ : ℝ) =
          smoothDensityMainTerm y x * Real.exp (delta x * smoothDensityExponent y x) :=
  sorry

end Ch15

end
