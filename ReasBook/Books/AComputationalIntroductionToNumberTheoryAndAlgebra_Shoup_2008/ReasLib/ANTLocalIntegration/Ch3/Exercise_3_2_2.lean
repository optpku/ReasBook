/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_2_2_Relations
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_5

/-!
# Exercise 3.2.2: the asymptotic relations `∼`, `Θ`, `O`, and `Ω`

The source (EXERCISE 3.2) asks, for eventually positive functions `f` and `g` of `x → ∞`:

(1) `f ∼ g` exactly when `f = (1 + o(1)) g`;
(2) `f ∼ g` implies `f = Θ(g)`;
(3) `f = Θ(g)` exactly when `f = O(g)` and `f = Ω(g)`;
(4) `f = Ω(g)` exactly when `g = O(f)`.

The canonical owners are mathlib's `Asymptotics.IsEquivalent` (`f ~[atTop] g`),
`Asymptotics.IsBigO` (`f =O[atTop] g`), and `Asymptotics.IsTheta` (`f =Θ[atTop] g`), together
with the project's source relations `Asymptotics.IsBigOmega` and `Asymptotics.IsThetaWithin`
from `Ch3.Definition_3_2_2`. The bracket `1 + o(1)` is read as a function `ψ` tending to `0` along
`atTop`, through the reusable generic-filter lemma `isEquivalent_iff_one_add_isLittleO` in
`Ch3.Exercise_3_2_2_Relations`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Exercise 3.2.2 (1): for eventually positive `f` and `g`, `f ∼ g` exactly when
`f = (1 + o(1)) g`, i.e. `f` agrees eventually with `(1 + ψ) * g` for some `ψ` tending to `0`
along `atTop`. Eventual positivity of `g` supplies an eventually nonzero multiplier. -/
theorem isEquivalent_iff_exists_tendsto_one_add [LinearOrder α] [Nonempty α]
    (f g : α → ℝ) (hg : EventuallyPositive atTop g) :
    f ~[atTop] g ↔
      ∃ ψ : α → ℝ, Tendsto ψ atTop (nhds 0) ∧ f =ᶠ[atTop] fun x ↦ (1 + ψ x) * g x :=
  sorry

/-- Exercise 3.2.2 (2): `f ∼ g` implies `f = Θ(g)` in the explicit two-sided sense
`IsThetaWithin atTop f g`, i.e. `c * g x ≤ f x ≤ d * g x` eventually for positive constants `c`,
`d`. No separate positivity hypothesis is needed: `hfg` already forces `g` to be eventually
positive (and nonzero). -/
theorem isEquivalent_isThetaWithin [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hg : EventuallyPositive atTop g) (hfg : f ~[atTop] g) :
    IsThetaWithin atTop f g :=
  sorry

/-- Exercise 3.2.2 (3): for eventually positive `f` and `g`, `f = Θ(g)` — the source's explicit
two-sided bound `IsThetaWithin atTop f g` — exactly when `f = O(g)` and `f = Ω(g)`. Eventual
positivity of `f` identifies the absolute value in `f =O[atTop] g` with the signed upper inequality
of the source; in the converse direction the lower bound `f = Ω(g)` supplies the missing
two-sided estimate. -/
theorem isThetaWithin_iff_isBigO_and_isBigOmega [LinearOrder α] [Nonempty α]
    (f g : α → ℝ) (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g) :
    IsThetaWithin atTop f g ↔ f =O[atTop] g ∧ IsBigOmega atTop f g :=
  sorry

/-- Exercise 3.2.2 (4): for eventually positive `f` and `g`, `f = Ω(g)` exactly when `g = O(f)`,
in the canonical form `g =O[atTop] f`. The equivalence itself holds without the positivity
hypotheses, which are retained here as the source's standing assumption. -/
theorem isBigOmega_iff_isBigO_comp [LinearOrder α] (f g : α → ℝ)
    (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g) :
    IsBigOmega atTop f g ↔ g =O[atTop] f :=
  sorry

/-- Companion to Exercise 3.2.2 (2): the same implication stated with mathlib's canonical
`Asymptotics.IsTheta` owner, `f ~[atTop] g → f =Θ[atTop] g`. -/
theorem isEquivalent_isTheta [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hfg : f ~[atTop] g) :
    f =Θ[atTop] g :=
  sorry

/-- Companion to Exercise 3.2.2 (3): for eventually positive `f` and `g`, mathlib's canonical
`f =Θ[atTop] g` splits into `f =O[atTop] g` and `IsBigOmega atTop f g`, and conversely these two
one-sided relations reassemble `f =Θ[atTop] g` under the extra lower bound `IsBigOmega atTop f g`.
That lower bound is the genuine side condition: `IsTheta` is unsigned, so it is not implied by
eventual positivity alone. The equivalence with the explicit two-sided bound is
`isThetaWithin_iff_isBigO_and_isBigOmega`. -/
theorem isTheta_iff_isBigO_and_isBigOmega_of_isBigOmega [LinearOrder α] [Nonempty α]
    (f g : α → ℝ) (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g)
    (hΩ : IsBigOmega atTop f g) :
    f =Θ[atTop] g ↔ f =O[atTop] g ∧ IsBigOmega atTop f g :=
  sorry

end

end Asymptotics
