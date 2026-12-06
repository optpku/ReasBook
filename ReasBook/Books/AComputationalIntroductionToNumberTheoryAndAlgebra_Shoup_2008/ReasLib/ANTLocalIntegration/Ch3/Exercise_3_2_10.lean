/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exercise 3.2.10: the relation `=Θ` and its congruences

The source asks that every claim of the previous exercise (Exercise 3.2.9, printed in the source as
"EXERCISE 3.9") hold with `∼` replaced by the `Theta` relation `=Θ(·)` of Definition 3.2.5.

The canonical owner is mathlib's `Asymptotics.IsTheta`, written `f =Θ[atTop] g`; the chapter's
literal two-sided bound reading via `Asymptotics.IsThetaWithin atTop f g` is recovered through
`Asymptotics.isThetaWithin_atTop_iff_isTheta_of_eventuallyPositive` (Definition 3.2.5). "Eventually
positive" is `Asymptotics.EventuallyPositive atTop`, which unfolds to `∀ᶠ x in atTop, 0 < f x`.
Each source clause is stated as its own theorem at the filter `atTop`, so eventual-positivity side
conditions are visible hypotheses rather than an ambient subtype. Reflexivity, symmetry,
transitivity, multiplication, division and the natural-exponent power law are mathlib's
`IsTheta.refl`, `IsTheta.symm`, `IsTheta.trans`, `IsTheta.mul`, `IsTheta.div`, `IsTheta.pow`;
addition, positive real powers and right composition with a function tending to infinity have no
direct mathlib closure and are stated here as new source-faithful atoms.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Exercise 3.2.10 (1): reflexivity of `=Θ` on eventually positive functions. -/
theorem isTheta_refl_eventuallyPositive [LinearOrder α] [Nonempty α] {f : α → ℝ}
    (hf : EventuallyPositive atTop f) : f =Θ[atTop] f :=
  sorry

/-- Exercise 3.2.10 (1): symmetry of `=Θ` on eventually positive functions. -/
theorem isTheta_symm_eventuallyPositive [LinearOrder α] [Nonempty α] {f g : α → ℝ}
    (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g)
    (hfg : f =Θ[atTop] g) : g =Θ[atTop] f :=
  sorry

/-- Exercise 3.2.10 (1): transitivity of `=Θ` on eventually positive functions. -/
theorem isTheta_trans_eventuallyPositive [LinearOrder α] [Nonempty α] {f g h : α → ℝ}
    (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g)
    (hh : EventuallyPositive atTop h) (hfg : f =Θ[atTop] g) (hgh : g =Θ[atTop] h) :
    f =Θ[atTop] h :=
  sorry

/-- Exercise 3.2.10 (2): `=Θ` is preserved by pointwise addition of eventually positive
functions, `f₁ + f₂ =Θ[atTop] g₁ + g₂` from `f₁ =Θ[atTop] g₁` and `f₂ =Θ[atTop] g₂`. -/
theorem isTheta_add [LinearOrder α] [Nonempty α] {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf₁ : EventuallyPositive atTop f₁) (hf₂ : EventuallyPositive atTop f₂)
    (hg₁ : EventuallyPositive atTop g₁) (hg₂ : EventuallyPositive atTop g₂)
    (h₁ : f₁ =Θ[atTop] g₁) (h₂ : f₂ =Θ[atTop] g₂) :
    (fun x ↦ f₁ x + f₂ x) =Θ[atTop] (fun x ↦ g₁ x + g₂ x) :=
  sorry

/-- Exercise 3.2.10 (2): `=Θ` is preserved by pointwise multiplication of eventually positive
functions, `f₁ * f₂ =Θ[atTop] g₁ * g₂` from `f₁ =Θ[atTop] g₁` and `f₂ =Θ[atTop] g₂`. -/
theorem isTheta_mul [LinearOrder α] [Nonempty α] {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf₁ : EventuallyPositive atTop f₁) (hf₂ : EventuallyPositive atTop f₂)
    (hg₁ : EventuallyPositive atTop g₁) (hg₂ : EventuallyPositive atTop g₂)
    (h₁ : f₁ =Θ[atTop] g₁) (h₂ : f₂ =Θ[atTop] g₂) :
    (fun x ↦ f₁ x * f₂ x) =Θ[atTop] (fun x ↦ g₁ x * g₂ x) :=
  sorry

/-- Exercise 3.2.10 (2): `=Θ` is preserved by pointwise division of eventually positive
functions, `f₁ / f₂ =Θ[atTop] g₁ / g₂` from `f₁ =Θ[atTop] g₁` and `f₂ =Θ[atTop] g₂`. -/
theorem isTheta_div [LinearOrder α] [Nonempty α] {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf₁ : EventuallyPositive atTop f₁) (hf₂ : EventuallyPositive atTop f₂)
    (hg₁ : EventuallyPositive atTop g₁) (hg₂ : EventuallyPositive atTop g₂)
    (h₁ : f₁ =Θ[atTop] g₁) (h₂ : f₂ =Θ[atTop] g₂) :
    (fun x ↦ f₁ x / f₂ x) =Θ[atTop] (fun x ↦ g₁ x / g₂ x) :=
  sorry

/-- Exercise 3.2.10 (3): for every real exponent `a > 0`, `f =Θ[atTop] g` implies
`f ^ a =Θ[atTop] g ^ a` (pointwise `Real.rpow`), for eventually positive `f` and `g`. -/
theorem isTheta_rpow [LinearOrder α] [Nonempty α] {f g : α → ℝ}
    (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g)
    (hfg : f =Θ[atTop] g) {a : ℝ} (ha : 0 < a) :
    (fun x ↦ f x ^ a) =Θ[atTop] (fun x ↦ g x ^ a) :=
  sorry

/-- Exercise 3.2.10 (4): right composition with a function `h` tending to infinity preserves `=Θ`:
if `h x → ∞` as `x → ∞` and `f =Θ[atTop] g`, then `f ∘ h =Θ[atTop] g ∘ h`. -/
theorem isTheta_comp_tendsto [LinearOrder α] [Nonempty α] [LinearOrder γ] [Nonempty γ]
    {f g : α → ℝ} {h : γ → α} (hf : EventuallyPositive atTop f)
    (hg : EventuallyPositive atTop g) (hfg : f =Θ[atTop] g) (hh : Tendsto h atTop atTop) :
    (f ∘ h) =Θ[atTop] (g ∘ h) :=
  sorry

end

end Asymptotics
