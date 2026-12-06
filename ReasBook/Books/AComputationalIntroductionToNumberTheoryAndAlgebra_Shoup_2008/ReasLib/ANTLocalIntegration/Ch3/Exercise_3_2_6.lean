/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_6
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exercise 3.2.6: ratio limits and `o`, `Θ`, `o`-reversal

The source (printed as EXERCISE 3.6) lets `f` and `g` be eventually positive functions for which
the ratio `f x / g x` tends to a limit `L`, possibly `L = ∞`, as `x → ∞`, and asserts that

* (a) if `L = 0`, then `f = o(g)`;
* (b) if `0 < L < ∞`, then `f = Θ(g)`;
* (c) if `L = ∞`, then `g = o(f)`.

Formalized with the chapter's standing hypotheses `EventuallyDefined` and `EventuallyPositive`
along `atTop`, the limit datum is a `Filter.Tendsto` statement: `nhds 0` in (a), `nhds L` with
`0 < L` in (b), and `atTop` for `L = ∞` in (c). The conclusions are mathlib's canonical
`f =o[atTop] g`, the source's explicit two-sided bound `IsThetaWithin atTop f g` of
Definition 3.2.5, and the reversed little-o `g =o[atTop] f`. The three clauses are independent
implications, so each is a separate declaration; no converse is claimed.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Exercise 3.2.6 (1): if `f` and `g` are eventually defined and eventually positive and
`f x / g x → 0` as `x → ∞`, then `f = o(g)`, i.e. `f =o[atTop] g`. -/
theorem exercise_3_2_6_ratio_limit_littleO [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hfdef : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hgpos : EventuallyPositive atTop g) (hfpos : EventuallyPositive atTop f)
    (hL : Tendsto (fun x ↦ f x / g x) atTop (nhds 0)) :
    f =o[atTop] g :=
  sorry

/-- Exercise 3.2.6 (2): if `f` and `g` are eventually defined and eventually positive and
`f x / g x → L` as `x → ∞` for a finite limit `L` with `0 < L`, then `f = Θ(g)`, i.e. the
two-sided bound `IsThetaWithin atTop f g`. -/
theorem exercise_3_2_6_ratio_limit_theta [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hfdef : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hgpos : EventuallyPositive atTop g) (hfpos : EventuallyPositive atTop f)
    (L : ℝ) (hLpos : 0 < L) (hL : Tendsto (fun x ↦ f x / g x) atTop (nhds L)) :
    IsThetaWithin atTop f g :=
  sorry

/-- Companion to Exercise 3.2.6 (2): the same ratio-limit hypotheses with strictly positive finite
limit `L` give mathlib's canonical two-sided relation `f =Θ[atTop] g`. This is the `=Θ` reading of
`IsThetaWithin atTop f g`; the explicit two-sided bound remains the main statement of (2). -/
theorem exercise_3_2_6_ratio_limit_isTheta [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hfdef : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hgpos : EventuallyPositive atTop g) (hfpos : EventuallyPositive atTop f)
    (L : ℝ) (hLpos : 0 < L) (hL : Tendsto (fun x ↦ f x / g x) atTop (nhds L)) :
    f =Θ[atTop] g :=
  sorry

/-- Exercise 3.2.6 (3): if `f` and `g` are eventually defined and eventually positive and
`f x / g x → ∞` as `x → ∞`, then `g = o(f)`, i.e. `g =o[atTop] f`. -/
theorem exercise_3_2_6_ratio_limit_littleO_symm [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hfdef : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hgpos : EventuallyPositive atTop g) (hfpos : EventuallyPositive atTop f)
    (hL : Tendsto (fun x ↦ f x / g x) atTop atTop) :
    g =o[atTop] f :=
  sorry

end

end Asymptotics
