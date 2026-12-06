/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually

/-!
# Definition 3.2.2: the asymptotic relations `O`, `Ω`, `Θ`, `o`, and `∼`

Under the standing hypothesis that `g` is *eventually positive*, i.e. `g x > 0` for all
sufficiently large `x`, the source defines the asymptotic relations of `f` and `g` by stating, for
`f, g : α → ℝ` on the chapter's domain `α` of `x → ∞`, that:

* `f = O(g)` means `|f x| ≤ c * g x` for some positive constant `c` and all sufficiently large `x`;
* `f = Ω(g)` means `f x ≥ c * g x` for some positive constant `c` and all sufficiently large `x`;
* `f = Θ(g)` means `c * g x ≤ f x ≤ d * g x` for some positive constants `c`, `d` and all
  sufficiently large `x`;
* `f = o(g)` means `f x / g x → 0` as `x → ∞`;
* `f ∼ g` means `f x / g x → 1` as `x → ∞`.

The formal owners of the relations that mathlib already owns are `Asymptotics.IsBigO`
(`f =O[atTop] g`), `Asymptotics.IsTheta` (`f =Θ[atTop] g`), `Asymptotics.IsLittleO`
(`f =o[atTop] g`), and `Asymptotics.IsEquivalent` (`f ~[atTop] g`), all generic in a filter and
instantiated here at `atTop` for `x → ∞`. This mathlib version has no dedicated big-Ω owner, so the
source's `f = Ω(g)` is recorded as the equivalent condition `g =O[atTop] f` (the source's own
Exercise 3.2(d)), together with a source-faithful named relation `IsBigOmega` for the tail form
`c * g x ≤ f x` eventually. The source's `Θ` two-sided bound is likewise given the explicit
`IsThetaWithin` owner, since `IsTheta` unfolds only to the two one-sided `IsBigO` facts.

This file records the source-facing positivity hypothesis as the existing foundation predicate
`Asymptotics.EventuallyPositive atTop g`, introduces the concrete data owners `IsBigOmega` and
`IsThetaWithin` with their tail characterizations, adds faithful tail bridges for `O`, `Ω`, `Θ`,
and identifies the canonical mathlib declarations for `O`, `Θ`, `o`, `∼` in a labeled `#check`
block.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- The reference function is strictly positive at every sufficiently large argument. -/
theorem eventuallyPositive_reference_iff {α : Type*} [LinearOrder α] [Nonempty α]
    (g : α → ℝ) :
    EventuallyPositive atTop g ↔ ∃ x₀, ∀ x, x₀ ≤ x → 0 < g x :=
  eventuallyPositive_atTop_iff g

/-- Definition 3.2.2 (1), `Ω`: the source's relation `f = Ω(g)`, meaning `f x ≥ c * g x` for some
positive constant `c` and all sufficiently large `x`, as an explicit concrete relation on `f` and
`g`. Its tail characterization is `isBigOmega_atTop_iff_tail`, and its equivalent form is
the canonical `g =O[atTop] f` (`isBigOmega_iff_isBigO`). -/
def IsBigOmega (l : Filter α) (f g : α → ℝ) : Prop :=
  ∃ c, 0 < c ∧ ∀ᶠ x in l, c * g x ≤ f x

/-- Definition 3.2.2 (2), `Θ`: the source's relation `f = Θ(g)`, meaning `c * g x ≤ f x ≤ d * g x`
for some positive constants `c`, `d` and all sufficiently large `x`, as an explicit concrete
relation on `f` and `g`. This is the explicit two-sided bound that `Asymptotics.IsTheta` only
unfolds to via the pair of one-sided `Asymptotics.IsBigO` facts. -/
def IsThetaWithin (l : Filter α) (f g : α → ℝ) : Prop :=
  ∃ c d, 0 < c ∧ 0 < d ∧ ∀ᶠ x in l, c * g x ≤ f x ∧ f x ≤ d * g x

/-- Definition 3.2.2 (3): the defining unfolding of `IsBigOmega`: `f = Ω(g)` along `l` exactly when
some positive `c` satisfies `c * g x ≤ f x` eventually along `l`. -/
theorem isBigOmega_iff (l : Filter α) (f g : α → ℝ) :
    IsBigOmega l f g ↔ ∃ c, 0 < c ∧ ∀ᶠ x in l, c * g x ≤ f x :=
  sorry

/-- Definition 3.2.2 (4): the defining unfolding of `IsThetaWithin`: `f = Θ(g)` along `l` exactly
when some positive `c`, `d` satisfy `c * g x ≤ f x ≤ d * g x` eventually along `l`. -/
theorem isThetaWithin_iff (l : Filter α) (f g : α → ℝ) :
    IsThetaWithin l f g ↔
      ∃ c d, 0 < c ∧ 0 < d ∧ ∀ᶠ x in l, c * g x ≤ f x ∧ f x ≤ d * g x :=
  sorry

/-- Definition 3.2.2 (5), `Ω` (tail form): `f = Ω(g)` along `atTop` exactly when the source's
condition `f x ≥ c * g x` holds for some positive constant `c` and all `x ≥ x₀`. -/
theorem isBigOmega_atTop_iff_tail [LinearOrder α] [Nonempty α] (f g : α → ℝ) :
    IsBigOmega atTop f g ↔ ∃ c, 0 < c ∧ ∃ x₀, ∀ x, x₀ ≤ x → c * g x ≤ f x :=
  sorry

/-- Definition 3.2.2 (6), `Θ` (tail form): `f = Θ(g)` along `atTop` exactly when the source's
two-sided condition `c * g x ≤ f x ≤ d * g x` holds for some positive constants `c`, `d` and all
`x ≥ x₀`. -/
theorem isThetaWithin_atTop_iff_tail [LinearOrder α] [Nonempty α] (f g : α → ℝ) :
    IsThetaWithin atTop f g ↔
      ∃ c d, 0 < c ∧ 0 < d ∧ ∃ x₀, ∀ x, x₀ ≤ x → c * g x ≤ f x ∧ f x ≤ d * g x :=
  sorry

/-- Definition 3.2.2 (7), `O` (tail form): when `g` is eventually positive,
the canonical `f =O[atTop] g` holds exactly when the
source's condition `|f x| ≤ c * g x` holds for some positive constant `c` and all `x ≥ x₀`. -/
theorem isBigO_atTop_iff_tail [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hg : EventuallyPositive atTop g) :
    f =O[atTop] g ↔ ∃ c, 0 < c ∧ ∃ x₀, ∀ x, x₀ ≤ x → |f x| ≤ c * g x :=
  sorry

/-- Definition 3.2.2 (8): for eventually positive `f` and `g`, the source's `f = Ω(g)`
is equivalent to the canonical `g =O[atTop] f`,
matching the source's own Exercise 3.2(d); this is the bridge that lets the chapter's `Ω` reuse
mathlib's big-O API. -/
theorem isBigOmega_iff_isBigO [LinearOrder α] (f g : α → ℝ)
    (hf : EventuallyPositive atTop f) (hg : EventuallyPositive atTop g) :
    IsBigOmega atTop f g ↔ g =O[atTop] f :=
  sorry

end

end Asymptotics

/- Definition 3.2.2 (9): the standing eventual-positivity hypothesis and the canonical
asymptotic relations at `atTop` for `x → ∞`. Mathlib owns `O`, `Θ`, `o`, and `∼`;
the source's explicit `Ω` and two-sided `Θ` relations have the owners defined above. -/
#check Asymptotics.EventuallyPositive atTop (fun x : ℝ ↦ x)
#check (fun x : ℝ ↦ x) =O[atTop] (fun x : ℝ ↦ x)
#check (fun x : ℝ ↦ x) =Θ[atTop] (fun x : ℝ ↦ x)
#check (fun x : ℝ ↦ x) =o[atTop] (fun x : ℝ ↦ x)
#check (fun x : ℝ ↦ x) ~[atTop] (fun x : ℝ ↦ x)
#check @Asymptotics.IsBigO
#check @Asymptotics.IsTheta
#check @Asymptotics.IsLittleO
#check @Asymptotics.IsEquivalent
#check Asymptotics.IsBigOmega
#check Asymptotics.IsThetaWithin
