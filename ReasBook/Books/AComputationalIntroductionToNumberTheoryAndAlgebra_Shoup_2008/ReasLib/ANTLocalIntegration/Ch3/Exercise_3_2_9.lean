/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exercise 3.2.9: the asymptotic-equivalence relation and its congruences

The source shows that `∼` is an equivalence relation on the eventually positive functions and that
it is preserved by the pointwise operations of addition, multiplication and division, by raising to
a positive real power, and by composing on the right with a function `h` that tends to infinity.

The canonical owner is mathlib's `Asymptotics.IsEquivalent`, written `f ~[atTop] g`; "eventually
positive" is the chapter predicate `Asymptotics.EventuallyPositive atTop`, whose definition
unfolds to `∀ᶠ x in atTop, 0 < f x`. Each source clause is stated as its own theorem at the filter `atTop`, so
the eventual-positivity side conditions of the source are visible hypotheses rather than an ambient
subtype. The closure laws are those of mathlib's `IsEquivalent.mul`, `IsEquivalent.div`,
`IsEquivalent.rpow` and `IsEquivalent.comp_tendsto`, together with the real closure of
`IsEquivalent` under addition of eventually nonnegative terms; no replacement relation is
introduced.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Exercise 3.2.9 (1): reflexivity of `∼` on eventually positive functions. -/
theorem isEquivalent_refl_eventuallyPositive [LinearOrder α] [Nonempty α] {f : α → ℝ}
    (hf : EventuallyPositive atTop f) : f ~[atTop] f :=
  sorry

/-- Exercise 3.2.9 (2): symmetry of `∼` on eventually positive functions. -/
theorem isEquivalent_symm_eventuallyPositive [LinearOrder α] [Nonempty α] {f g : α → ℝ}
    (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g)
    (hfg : f ~[atTop] g) : g ~[atTop] f :=
  sorry

/-- Exercise 3.2.9 (3): transitivity of `∼` on eventually positive functions. -/
theorem isEquivalent_trans_eventuallyPositive [LinearOrder α] [Nonempty α] {f g h : α → ℝ}
    (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g)
    (hh : EventuallyPositive atTop h) (hfg : f ~[atTop] g) (hgh : g ~[atTop] h) :
    f ~[atTop] h :=
  sorry

/-- Exercise 3.2.9 (4): `∼` is preserved by pointwise addition of eventually positive functions,
`f₁ + f₂ ~[atTop] g₁ + g₂` from `f₁ ~[atTop] g₁` and `f₂ ~[atTop] g₂`. -/
theorem isEquivalent_add [LinearOrder α] [Nonempty α] {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf₁ : EventuallyPositive atTop f₁) (hf₂ : EventuallyPositive atTop f₂)
    (hg₁ : EventuallyPositive atTop g₁) (hg₂ : EventuallyPositive atTop g₂)
    (h₁ : f₁ ~[atTop] g₁) (h₂ : f₂ ~[atTop] g₂) :
    (fun x ↦ f₁ x + f₂ x) ~[atTop] (fun x ↦ g₁ x + g₂ x) :=
  sorry

/-- Exercise 3.2.9 (5): `∼` is preserved by pointwise multiplication of eventually positive
functions, `f₁ * f₂ ~[atTop] g₁ * g₂` from `f₁ ~[atTop] g₁` and `f₂ ~[atTop] g₂`. -/
theorem isEquivalent_mul [LinearOrder α] [Nonempty α] {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf₁ : EventuallyPositive atTop f₁) (hf₂ : EventuallyPositive atTop f₂)
    (hg₁ : EventuallyPositive atTop g₁) (hg₂ : EventuallyPositive atTop g₂)
    (h₁ : f₁ ~[atTop] g₁) (h₂ : f₂ ~[atTop] g₂) :
    (fun x ↦ f₁ x * f₂ x) ~[atTop] (fun x ↦ g₁ x * g₂ x) :=
  sorry

/-- Exercise 3.2.9 (6): `∼` is preserved by pointwise division of eventually positive functions,
`f₁ / f₂ ~[atTop] g₁ / g₂` from `f₁ ~[atTop] g₁` and `f₂ ~[atTop] g₂`. -/
theorem isEquivalent_div [LinearOrder α] [Nonempty α] {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf₁ : EventuallyPositive atTop f₁) (hf₂ : EventuallyPositive atTop f₂)
    (hg₁ : EventuallyPositive atTop g₁) (hg₂ : EventuallyPositive atTop g₂)
    (h₁ : f₁ ~[atTop] g₁) (h₂ : f₂ ~[atTop] g₂) :
    (fun x ↦ f₁ x / f₂ x) ~[atTop] (fun x ↦ g₁ x / g₂ x) :=
  sorry

/-- Exercise 3.2.9 (7): for every real exponent `a > 0`, `f ~[atTop] g` implies
`f ^ a ~[atTop] g ^ a` (pointwise `Real.rpow`), for eventually positive `f` and `g`. -/
theorem isEquivalent_rpow [LinearOrder α] [Nonempty α] {f g : α → ℝ}
    (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g)
    (hfg : f ~[atTop] g) {a : ℝ} (ha : 0 < a) :
    (fun x ↦ f x ^ a) ~[atTop] (fun x ↦ g x ^ a) :=
  sorry

/-- Exercise 3.2.9 (8): right composition with a function `h` tending to infinity preserves `∼`:
if `h x → ∞` as `x → ∞` and `f ~[atTop] g`, then `f ∘ h ~[atTop] g ∘ h`. -/
theorem isEquivalent_comp_tendsto [LinearOrder α] [Nonempty α] [LinearOrder γ] [Nonempty γ]
    {f g : α → ℝ} {h : γ → α} (hf : EventuallyPositive atTop f)
    (hg : EventuallyPositive atTop g) (hfg : f ~[atTop] g) (hh : Tendsto h atTop atTop) :
    (f ∘ h) ~[atTop] (g ∘ h) :=
  sorry

end

end Asymptotics

-- Canonical owners reused by the statements above, recorded as anchors.
#check @Asymptotics.IsEquivalent.refl
#check @Asymptotics.IsEquivalent.symm
#check @Asymptotics.IsEquivalent.trans
#check @Asymptotics.IsEquivalent.mul
#check @Asymptotics.IsEquivalent.div
#check @Asymptotics.IsEquivalent.rpow
#check @Asymptotics.IsEquivalent.comp_tendsto
#check @Asymptotics.IsEquivalent.add_add_of_nonneg
