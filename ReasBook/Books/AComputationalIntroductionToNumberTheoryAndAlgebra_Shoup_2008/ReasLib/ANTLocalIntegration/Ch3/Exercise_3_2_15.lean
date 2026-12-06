/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_2_13_IntervalIntegrable

/-!
# Exercise 3.2.15: transferring `f ~ g` to the indefinite integrals

The source (Exercise 3.15) assumes that `f` and `g` are piece-wise continuous on `[a, ∞)`
(see §A4) and that both are eventually positive. For `x ≥ a` it sets

`F x := ∫_a^x f(t) dt` and `G x := ∫_a^x g(t) dt`.

It then asks to show that if `f ∼ g` and `G(x) → ∞` as `x → ∞`, then `F ∼ G`. The chapter's `∼` is
the canonical mathlib asymptotic equivalence along `atTop`, `f ~[atTop] g`, and the integrals are
mathlib's interval integrals `∫ t in a..x, f t`. The §A4 regularity hypothesis is carried by the
reusable owner `Asymptotics.IntervalIntegrableOnTail` from
`Ch3.Exercise_3_2_13_IntervalIntegrable`, matching the tail-interval existence of the definite
integrals; the eventual-positivity hypotheses are the chapter's `Asymptotics.EventuallyPositive`,
and `G(x) → ∞` is `Tendsto G atTop atTop`.

The main labeled entry `Asymptotics.integral_isEquivalent_integral` states the exercise. Its
companion `Asymptotics.integral_isEquivalent_integral_ratio` exposes the source's literal §3.1
reading `F(x)/G(x) → 1` through mathlib's `Asymptotics.isEquivalent_iff_tendsto_one`.

This is the exact parallel of the sibling `Ch3/Exercise_3_2_13.lean`, which transfers `f = O(g)` to
`F =O[atTop] G` under the same regularity and positivity hypotheses.
-/

open Asymptotics Filter intervalIntegral MeasureTheory
open scoped Topology

public section

/-- Exercise 3.2.15 (1): let `f` and `g` be piece-wise continuous on `[a, ∞)` (carried as interval
integrability on every tail interval `[a, b]`, `b ≥ a`), with both `f` and `g` eventually positive.
For `x ≥ a` write `F x = ∫ t in a..x, f t` and `G x = ∫ t in a..x, g t`. If `f ~[atTop] g` and
`G(x) → ∞` as `x → ∞`, then `F ~[atTop] G`, i.e.
`(fun x ↦ ∫ t in a..x, f t) ~[atTop] (fun x ↦ ∫ t in a..x, g t)`. -/
theorem integral_isEquivalent_integral {f g : ℝ → ℝ} {a : ℝ}
    (hf : IntervalIntegrableOnTail f a) (hg : IntervalIntegrableOnTail g a)
    (hfpos : EventuallyPositive atTop f) (hgpos : EventuallyPositive atTop g)
    (hfg : f ~[atTop] g) (hGtop : Tendsto (fun x ↦ ∫ t in a..x, g t) atTop atTop) :
    (fun x ↦ ∫ t in a..x, f t) ~[atTop] fun x ↦ ∫ t in a..x, g t :=
  sorry

/-- Exercise 3.2.15 (2): the source's literal §3.1 reading of `F ∼ G` in ratio form, namely that the
quotient `F(x)/G(x)` tends to `1` as `x → ∞`. This is the `Asymptotics.isEquivalent_iff_tendsto_one`
form of the main statement; the eventual non-vanishing of `G`, which that lemma requires, is
supplied by the hypotheses and deferred to the proof stage. -/
theorem integral_isEquivalent_integral_ratio {f g : ℝ → ℝ} {a : ℝ}
    (hf : IntervalIntegrableOnTail f a) (hg : IntervalIntegrableOnTail g a)
    (hfpos : EventuallyPositive atTop f) (hgpos : EventuallyPositive atTop g)
    (hfg : f ~[atTop] g) (hGtop : Tendsto (fun x ↦ ∫ t in a..x, g t) atTop atTop) :
    Tendsto (fun x ↦ (∫ t in a..x, f t) / (∫ t in a..x, g t)) atTop (𝓝 1) :=
  sorry

/-- The printed piecewise-continuous form of the asymptotic integral equivalence. -/
theorem source_piecewise_integral_isEquivalent {f g : ℝ → ℝ} {a : ℝ}
    (hf : SourcePiecewiseContinuousOnTail f a) (hg : SourcePiecewiseContinuousOnTail g a)
    (hfpos : EventuallyPositive atTop f) (hgpos : EventuallyPositive atTop g)
    (hfg : f ~[atTop] g) (hGtop : Tendsto (fun x ↦ ∫ t in a..x, g t) atTop atTop) :
    (fun x ↦ ∫ t in a..x, f t) ~[atTop] fun x ↦ ∫ t in a..x, g t :=
  integral_isEquivalent_integral hf.intervalIntegrable hg.intervalIntegrable hfpos hgpos hfg hGtop

end


-- Exercise 3.2.15: the canonical owners reused by the statement above, recorded as anchors. The
-- source's `f ∼ g` is `Asymptotics.IsEquivalent` at `atTop`; the §A4 regularity is the reusable
-- `Asymptotics.IntervalIntegrableOnTail`; the definite integrals are mathlib interval integrals of
-- `IntervalIntegrable` functions; and the eventual-positivity hypotheses are
-- `Asymptotics.EventuallyPositive`.
#check Asymptotics.IsEquivalent
#check Asymptotics.IntervalIntegrableOnTail
#check IntervalIntegrable
#check intervalIntegral
#check Asymptotics.EventuallyPositive
