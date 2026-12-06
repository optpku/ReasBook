/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_6
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Definition 3.2.7: asymptotic equality

The source writes `f ∼ g` when `f x / g x → 1` as `x → ∞`, read "`f` is asymptotically equal to
`g`". The canonical owner of this notion is mathlib's `Asymptotics.IsEquivalent`, written
`f ~[atTop] g`; the ratio reading is the specialization to `atTop` of mathlib's
`Asymptotics.isEquivalent_iff_tendsto_one`.

The ratio `f x / g x` is only faithfully a reading of `f ~[atTop] g` when `g` is eventually
nonzero: if `g` vanishes on a tail, the degenerate `0 / 0 = 0` convention can make
`f ~[atTop] g` hold while the ratio does not tend to `1`. The source's standing assumption that
`g` is eventually positive supplies the eventual nonzero condition for real-valued `g`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Definition 3.2.7: under the source's standing hypotheses that `f` and `g` are eventually
defined and `g` is eventually positive (hence eventually nonzero), the source's `f ∼ g` — the
canonical `f ~[atTop] g` — holds exactly when `f x / g x → 1` as `x → ∞`. -/
theorem isEquivalent_atTop_iff_tendsto_div [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hf : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hg : EventuallyPositive atTop g) :
    f ~[atTop] g ↔ Filter.Tendsto (fun x ↦ f x / g x) atTop (nhds 1) :=
  sorry

/-- Elimination direction of the ratio reading: if `g` is eventually positive and
`f ~[atTop] g`, then `f x / g x → 1` as `x → ∞`. -/
theorem IsEquivalent.tendsto_div_atTop [LinearOrder α] [Nonempty α] {f g : α → ℝ}
    (hg : EventuallyPositive atTop g) (h : f ~[atTop] g) :
    Filter.Tendsto (fun x ↦ f x / g x) atTop (nhds 1) :=
  sorry

/-- Introduction direction of the ratio reading: if `f x / g x → 1` as `x → ∞`, then
`f ~[atTop] g`; no eventual-nonzero hypothesis on `g` is needed here. -/
theorem isEquivalent_atTop_of_tendsto_div [LinearOrder α] [Nonempty α] {f g : α → ℝ}
    (h : Filter.Tendsto (fun x ↦ f x / g x) atTop (nhds 1)) :
    f ~[atTop] g :=
  sorry

/-- Standard source example for asymptotic equality: `x ^ 2` is asymptotically equal to
`x ^ 2 - 10 * x + 1` as `x → ∞`. -/
theorem isEquivalent_atTop_quadratic_sourceExample :
    (fun x : ℝ ↦ x ^ 2) ~[atTop] (fun x : ℝ ↦ x ^ 2 - 10 * x + 1) :=
  sorry

end

end Asymptotics
