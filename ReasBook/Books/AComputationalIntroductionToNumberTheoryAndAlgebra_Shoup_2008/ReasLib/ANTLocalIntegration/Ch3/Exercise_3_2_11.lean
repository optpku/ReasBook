/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exercise 3.2.11: logarithms and asymptotic classes

For eventually positive functions `f` and `g`, the source shows that

* `f = Θ(g)` if and only if `log f = log g + O(1)`;
* `f ∼ g` if and only if `log f = log g + o(1)`.

The source's `Θ` is the explicit two-sided bound `Asymptotics.IsThetaWithin`, and `∼` is the
canonical `Asymptotics.IsEquivalent`. The additive logarithmic terms are formalized as the
difference `fun x ↦ Real.log (f x) - Real.log (g x)` being `O(1)` or `o(1)`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Exercise 3.2.11 (a): for eventually positive functions `f` and `g`, the source's
`f = Θ(g)` holds if and only if `log f - log g` is bounded, i.e.
`log f = log g + O(1)`. -/
theorem isThetaWithin_atTop_iff_log_sub_log_isBigO_log [LinearOrder α] [Nonempty α]
    (f g : α → ℝ) (hfDef : EventuallyDefined atTop f) (hgDef : EventuallyDefined atTop g)
    (hfPos : EventuallyPositive atTop f) (hgPos : EventuallyPositive atTop g) :
    IsThetaWithin atTop f g ↔
      (fun x ↦ Real.log (f x) - Real.log (g x)) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
  sorry

/-- Exercise 3.2.11 (b): for eventually positive functions `f` and `g`, the asymptotic equality
`f ∼ g` holds if and only if `log f - log g → 0`, i.e. `log f = log g + o(1)`. -/
theorem isEquivalent_atTop_iff_log_sub_log_isLittleO_log [LinearOrder α] [Nonempty α]
    (f g : α → ℝ) (hfDef : EventuallyDefined atTop f) (hgDef : EventuallyDefined atTop g)
    (hfPos : EventuallyPositive atTop f) (hgPos : EventuallyPositive atTop g) :
    f ~[atTop] g ↔ (fun x ↦ Real.log (f x) - Real.log (g x)) =o[atTop] (fun _ ↦ (1 : ℝ)) :=
  sorry

end

end Asymptotics
