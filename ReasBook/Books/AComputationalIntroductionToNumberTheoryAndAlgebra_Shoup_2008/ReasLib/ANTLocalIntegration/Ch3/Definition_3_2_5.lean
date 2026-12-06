/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2
public import Mathlib.Order.Defs.LinearOrder

/-!
# Definition 3.2.5: big-Theta notation

The source writes `f = Θ(g)` when `c * g x ≤ f x ≤ d * g x` for some positive constants `c`, `d`
and all sufficiently large `x`, under the §3.1 standing assumptions that `f` and `g` are defined
for all sufficiently large `x` and that `g` is eventually positive.

The explicit two-sided bound is owned by the project relation `Asymptotics.IsThetaWithin` from
`Ch3.Definition_3_2_2`, whose `atTop` tail bridge `isThetaWithin_atTop_iff_tail` spells out the
source's `x ≥ x₀` condition. This item states that bridge with the standing hypotheses carried
along, records the source's consequence that `f` is eventually positive, and adds the `O ∧ Ω`
reading and a positivity-aware comparison with mathlib's `Asymptotics.IsTheta`.

Mathlib's `Asymptotics.IsTheta` is the two-sided big-O pair and admits a vanishing or eventually
zero `f` (e.g. `f x = 0`, `g x = 1`, or `f x = 1`, `g x = 0`), so an equivalence with the source
bound needs both eventual positivity and the explicit lower bound `IsBigOmega`.
-/

open Filter

namespace Asymptotics

public section

/-- Definition 3.2.5: under the standing hypotheses that `f` and `g` are eventually defined and
that `g` is eventually positive, the source's `f = Θ(g)` — the relation
`Asymptotics.IsThetaWithin atTop f g` — is given by `c * g x ≤ f x ≤ d * g x` for some positive
constants `c`, `d` and all `x ≥ x₀`. -/
theorem isThetaWithin_atTop_iff_tail_def [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hf : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hg : EventuallyPositive atTop g) :
    IsThetaWithin atTop f g ↔
      ∃ c d, 0 < c ∧ 0 < d ∧ ∃ x₀, ∀ x, x₀ ≤ x → c * g x ≤ f x ∧ f x ≤ d * g x :=
  sorry

/-- Definition 3.2.5: writing `f = Θ(g)` with `g` eventually positive forces `f` to be eventually
positive, since `f x ≥ c * g x > 0` eventually for the positive lower constant `c` of the
two-sided bound. -/
theorem IsThetaWithin.eventuallyPositive [LinearOrder α] [Nonempty α] {f g : α → ℝ}
    (h : IsThetaWithin atTop f g) (hg : EventuallyPositive atTop g) :
    EventuallyPositive atTop f :=
  sorry

/-- Definition 3.2.5: the source's reading of `f = Θ(g)` as `f = O(g)` together with the lower
bound `f = Ω(g)`: the explicit two-sided bound yields both one-sided relations. The converse fails
in general (`f x = 0`, `g x = 1` satisfies `f =O[atTop] g` and `IsBigOmega atTop f g` but not the
signed lower bound), so it is stated separately with hypothesis-side lower bounds. -/
theorem isThetaWithin_isBigO_and_isBigOmega [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (h : IsThetaWithin atTop f g) :
    f =O[atTop] g ∧ IsBigOmega atTop f g :=
  sorry

/-- Definition 3.2.5: conversely, for eventually positive `f` and `g` with a lower bound
`f = Ω(g)`, the one-sided relations `f =O[atTop] g` and `IsBigOmega atTop f g` reconstruct the
source's two-sided bound `IsThetaWithin atTop f g`. -/
theorem isThetaWithin_of_isBigO_and_isBigOmega [LinearOrder α] [Nonempty α] {f g : α → ℝ}
    (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g)
    (hO : f =O[atTop] g) (hΩ : IsBigOmega atTop f g) :
    IsThetaWithin atTop f g :=
  sorry

/-- Definition 3.2.5: the `O ∧ Ω` reading of `f = Θ(g)` as an equivalence, valid once the lower
bound `f = Ω(g)` is carried as an explicit hypothesis; eventual positivity of `f` and `g` links
the absolute value in `f =O[atTop] g` with the signed inequalities of the source. -/
theorem isThetaWithin_iff_isBigO_and_isBigOmega_of_eventuallyPositive
    [LinearOrder α] [Nonempty α] {f g : α → ℝ} (hf : EventuallyPositive atTop f)
    (hg : EventuallyPositive atTop g) (hΩ : IsBigOmega atTop f g) :
    IsThetaWithin atTop f g ↔ f =O[atTop] g ∧ IsBigOmega atTop f g :=
  sorry

/-- Definition 3.2.5: for eventually positive `f` and `g` satisfying the lower bound
`f = Ω(g)`, the source's explicit two-sided bound `IsThetaWithin atTop f g` is equivalent to
mathlib's canonical `f =Θ[atTop] g`. The `Ω` hypothesis cannot be dropped (take `f x = 0`,
`g x = 1`); the positivity hypotheses identify `IsBigO` with the signed upper inequality. -/
theorem isThetaWithin_atTop_iff_isTheta_of_eventuallyPositive [LinearOrder α] [Nonempty α]
    {f g : α → ℝ} (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g)
    (hΩ : IsBigOmega atTop f g) :
    IsThetaWithin atTop f g ↔ f =Θ[atTop] g :=
  sorry

end

end Asymptotics

/- Definition 3.2.5: canonical reuse. The explicit two-sided bound is owned by
`Asymptotics.IsThetaWithin` and mathlib's `Asymptotics.IsTheta` is the canonical relation
`f =Θ[atTop] g` compared with it. -/
#check Asymptotics.IsThetaWithin atTop (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x ^ 2)
#check (fun x : ℝ ↦ x ^ 2) =Θ[atTop] (fun x : ℝ ↦ 2 * x ^ 2)
