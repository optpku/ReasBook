/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_2_13_IntervalIntegrable

/-!
# Exercise 3.2.13: transferring `f = O(g)` to the indefinite integrals

The source (Exercise 3.13) assumes `f` and `g` are piece-wise continuous on `[a, ∞)`
(see §A4) with `g` eventually positive. For `x ≥ a` it sets

`F x := ∫_a^x f(t) dt` and `G x := ∫_a^x g(t) dt`.

It then asks to show that if `f = O(g)` and `G` is eventually positive, then `F = O(G)`. The
chapter's `O` is the canonical mathlib big-O along `atTop`, `f =O[atTop] g`, and the integrals are
mathlib's interval integrals `∫ t in a..x, f t`. The §A4 regularity hypothesis is carried by the
reusable owner `Asymptotics.IntervalIntegrableOnTail` from
`Ch3.Exercise_3_2_13_IntervalIntegrable`, matching the tail-interval existence of the definite
integrals; `g`'s and `G`'s eventual positivity are the chapter's
`Asymptotics.EventuallyPositive atTop`.

The two labeled entries are `Asymptotics.integral_isBigO_integral` (1), stating the exercise in the
chapter's `=O[atTop]` vocabulary, and `Asymptotics.integral_isBigO_integral_tail` (2), exposing the
source's literal explicit-constant tail form `|F x| ≤ C * G x` eventually.
-/

open Asymptotics Filter intervalIntegral MeasureTheory

public section

/-- Exercise 3.2.13 (1): let `f` and `g` be piece-wise continuous on `[a, ∞)` (carried as interval
integrability on every tail interval `[a, b]`, `b ≥ a`), with `g` eventually positive.
For `x ≥ a` write `F x = ∫ t in a..x, f t` and `G x = ∫ t in a..x, g t`. If
`f =O[atTop] g` and `G` is eventually positive, then `F =O[atTop] G`, i.e.
`(fun x ↦ ∫ t in a..x, f t) =O[atTop] (fun x ↦ ∫ t in a..x, g t)`. -/
theorem integral_isBigO_integral {f g : ℝ → ℝ} {a : ℝ}
    (hf : IntervalIntegrableOnTail f a) (hg : IntervalIntegrableOnTail g a)
    (hgpos : EventuallyPositive atTop g) (hfg : f =O[atTop] g)
    (hGpos : EventuallyPositive atTop fun x ↦ ∫ t in a..x, g t) :
    (fun x ↦ ∫ t in a..x, f t) =O[atTop] fun x ↦ ∫ t in a..x, g t :=
  sorry

/-- Exercise 3.2.13 (2): the source's literal §3.1 constant-bound reading of `F = O(G)`, namely
`∃ c, |F x| ≤ c * G x` for all sufficiently large `x`. This is the tail re-presentation of the
main statement (1) with an explicit positive constant `C`, i.e.
`|∫ t in a..x, f t| ≤ C * (∫ t in a..x, g t)` eventually along `atTop`. -/
theorem integral_isBigO_integral_tail {f g : ℝ → ℝ} {a : ℝ}
    (hf : IntervalIntegrableOnTail f a) (hg : IntervalIntegrableOnTail g a)
    (hgpos : EventuallyPositive atTop g) (hfg : f =O[atTop] g)
    (hGpos : EventuallyPositive atTop fun x ↦ ∫ t in a..x, g t) :
    ∃ C, 0 < C ∧ ∀ᶠ x in atTop, |∫ t in a..x, f t| ≤ C * (∫ t in a..x, g t) :=
  sorry


/-- The printed piecewise-continuous form of the asymptotic integral bound. -/
theorem source_piecewise_integral_isBigO {f g : ℝ → ℝ} {a : ℝ}
    (hf : SourcePiecewiseContinuousOnTail f a) (hg : SourcePiecewiseContinuousOnTail g a)
    (hgpos : EventuallyPositive atTop g) (hfg : f =O[atTop] g)
    (hGpos : EventuallyPositive atTop fun x ↦ ∫ t in a..x, g t) :
    (fun x ↦ ∫ t in a..x, f t) =O[atTop] fun x ↦ ∫ t in a..x, g t :=
  integral_isBigO_integral hf.intervalIntegrable hg.intervalIntegrable hgpos hfg hGpos

end


-- Exercise 3.2.13: the canonical owners reused by the statement above, recorded as anchors. The
-- source's `f = O(g)` is `Asymptotics.IsBigO` at `atTop`; the §A4 regularity is the reusable
-- `Asymptotics.IntervalIntegrableOnTail`; the definite integrals are mathlib interval integrals of
-- `IntervalIntegrable` functions; and the eventual-positivity hypotheses are
-- `Asymptotics.EventuallyPositive`.
#check Asymptotics.IsBigO
#check Asymptotics.IntervalIntegrableOnTail
#check IntervalIntegrable
#check intervalIntegral
#check Asymptotics.EventuallyPositive
