/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7

/-!
# Remark 3.2.1: eventual positivity is forced by `Ω`, `Θ`, and `∼`, but not by `O` or `o`

The source observes that, by the definitions of §3.1, if we write `f = Ω(g)`, `f = Θ(g)`, or
`f ∼ g` (with the chapter's standing hypothesis that `g` is eventually positive), then `f` — in
addition to `g` — is eventually positive. By contrast, writing `f = O(g)` or `f = o(g)` does not
force `f` to be eventually positive.

The relation owners are already in place: `Asymptotics.IsBigOmega`, `Asymptotics.IsThetaWithin`
from `Ch3.Definition_3_2_2`, mathlib's `Asymptotics.IsBigO`, `Asymptotics.IsLittleO`, and
`Asymptotics.IsEquivalent`, and the project predicate `Asymptotics.EventuallyPositive`. This remark
therefore introduces no new owner; it records the three one-way implications (the remark says "it
must be the case", not an equivalence) and two concrete real-valued witnesses — `f x = 0` against
`g x = 1` for `O`, and `f x = 0` against `g x = x` for `o` — that refute the converse for the
one-sided relations.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Remark 3.2.1 (1): writing `f = Ω(g)` with `g` eventually positive forces `f` to be eventually
positive, since the positive lower constant `c` of `Asymptotics.IsBigOmega atTop f g` gives
`c * g x ≤ f x` and `0 < g x` on an eventual tail. -/
theorem eventuallyPositive_of_isBigOmega {α : Type} [LinearOrder α] [Nonempty α]
    {f g : α → ℝ} (hg : Asymptotics.EventuallyPositive atTop g)
    (h : Asymptotics.IsBigOmega atTop f g) :
    Asymptotics.EventuallyPositive atTop f :=
  sorry

/-- Remark 3.2.1 (2): writing `f = Θ(g)` with `g` eventually positive forces `f` to be eventually
positive, since `Asymptotics.IsThetaWithin atTop f g` gives `f x ≥ c * g x > 0` on an eventual
tail. -/
theorem eventuallyPositive_of_isThetaWithin {α : Type} [LinearOrder α] [Nonempty α]
    {f g : α → ℝ} (hg : Asymptotics.EventuallyPositive atTop g)
    (h : Asymptotics.IsThetaWithin atTop f g) :
    Asymptotics.EventuallyPositive atTop f :=
  sorry

/-- Remark 3.2.1 (3): writing `f ∼ g` with `g` eventually positive forces `f` to be eventually
positive, since `f x / g x → 1` puts `f x / g x > 1 / 2` on an eventual tail and `g x > 0` there. -/
theorem eventuallyPositive_of_isEquivalent {α : Type} [LinearOrder α] [Nonempty α]
    {f g : α → ℝ} (hg : Asymptotics.EventuallyPositive atTop g)
    (h : f ~[atTop] g) :
    Asymptotics.EventuallyPositive atTop f :=
  sorry

/-- Remark 3.2.1 (4): the constant zero function satisfies `f =O[atTop] g` with `g x = 1` (here `g`
is eventually positive) while `f` is not eventually positive, so writing `f = O(g)` does not force
`f` to be eventually positive. -/
theorem isBigO_const_zero_const_one_and_not_eventuallyPositive :
    (fun _ : ℝ ↦ (0 : ℝ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ¬ Asymptotics.EventuallyPositive atTop (fun _ : ℝ ↦ (0 : ℝ)) :=
  sorry

/-- Remark 3.2.1 (5): the constant zero function satisfies `f = o(g)` with `g x = x`, so writing
`f = o(g)` does not force `f` to be eventually positive. -/
theorem isLittleO_const_zero_id_and_not_eventuallyPositive :
    (fun _ : ℝ ↦ (0 : ℝ)) =o[atTop] (fun x : ℝ ↦ x) ∧
      ¬ Asymptotics.EventuallyPositive atTop (fun _ : ℝ ↦ (0 : ℝ)) :=
  sorry

end

end Asymptotics
