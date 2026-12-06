/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The logarithmic integral `li` and the PNT error exponent `κ`

This module owns the two concrete real-valued functions on which the §5.5.2 error term in the
prime number theorem is built. Following Shoup, §5.5.2, the *logarithmic integral* is

  `li(x) = ∫_2^x dt / log t`,

read here as mathlib's interval integral `∫ t in (2 : ℝ)..x, 1 / Real.log t`, which is the total
convention of `intervalIntegral` (no domain restriction on `x`), and the *PNT error exponent* is

  `κ(x) = (log x)^{3/5} · (log log x)^{-1/5}`,

read here as `(Real.log x) ^ (3/5 : ℝ) * (Real.log (Real.log x)) ^ (-(1/5) : ℝ)`.

Both are concrete, noncomputable data in `Type` (functions `ℝ → ℝ`), not `Prop` predicates, and
they are introduced here rather than inside the source-facing target so that the later §5.6
error-term items can import them directly. The `_def` lemmas expose the defining expressions for
downstream rewriting, and `pntErrorExponent_pos` records the eventual positivity of `κ` that the
standing big-O vocabulary of the chapter assumes of the error term's comparison function.

Nothing here is canonical in mathlib (there is no `li` and no `κ`); these are new concrete owners.
-/

@[expose] public section

open MeasureTheory

namespace Nat

/-- The logarithmic integral `li(x) = ∫_2^x dt / log t` of the source, the leading term in the
prime number theorem's approximation `π(x) = li(x) + O(x e^{-c κ(x)})`. It is defined as the
mathlib interval integral `∫ t in (2 : ℝ)..x, 1 / Real.log t`, which is a total function of the real
variable `x`; the source's restriction to `x ≥ 2` is the range on which the value is used. -/
noncomputable def logarithmicIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- The defining unfolding of the logarithmic integral: `li(x)` is the interval integral
`∫ t in (2 : ℝ)..x, 1 / Real.log t`. This is the normal form into which `logarithmicIntegral`
rewrites for downstream integral computations. -/
theorem logarithmicIntegral_def (x : ℝ) :
    logarithmicIntegral x = ∫ t in (2 : ℝ)..x, 1 / Real.log t :=
  sorry

/-- The PNT error exponent `κ(x) = (log x)^{3/5} (log log x)^{-1/5}` of the source, the decreasing
exponent controlling the error term `x e^{-c κ(x)}` in the prime number theorem bound
`π(x) = li(x) + O(x e^{-c κ(x)})`. It is the concrete real-valued function of `x`. -/
noncomputable def pntErrorExponent (x : ℝ) : ℝ :=
  (Real.log x) ^ (3 / 5 : ℝ) * (Real.log (Real.log x)) ^ (-(1 / 5) : ℝ)

/-- The defining unfolding of the PNT error exponent: `κ(x)` is
`(log x)^{3/5} (log log x)^{-1/5}`, i.e. the product
`(Real.log x) ^ (3 / 5 : ℝ) * (Real.log (Real.log x)) ^ (-(1 / 5) : ℝ)`. This is the normal form
into which `pntErrorExponent` rewrites. -/
theorem pntErrorExponent_def (x : ℝ) :
    pntErrorExponent x =
      (Real.log x) ^ (3 / 5 : ℝ) * (Real.log (Real.log x)) ^ (-(1 / 5) : ℝ) :=
  sorry

/-- The PNT error exponent is eventually positive: `κ(x) > 0` for all sufficiently large `x`. The
source's error term `x e^{-c κ(x)}` is compared against `π(x) - li(x)` as the comparison function
`g` of the chapter's big-O vocabulary, which assumes `g` eventually positive; this lemma supplies
that standing side condition. It is a proof obligation, deferred here. -/
theorem pntErrorExponent_pos : ∀ᶠ x in Filter.atTop, 0 < pntErrorExponent x :=
  sorry

end Nat
