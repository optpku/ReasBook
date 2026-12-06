/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Eventually defined and eventually positive functions

The source's asymptotic notation (big-O `O`, big-Ω `Ω`, big-Θ `Θ`, little-o `o`, and asymptotic
equality `∼`) is only concerned with the behaviour of `f x` and `g x` as `x → ∞`. Accordingly the
source does not require `f` and `g` to be everywhere defined: it only requires that they are defined
for all sufficiently large `x`, where "for all sufficiently large `x`" means "for some `x₀` and all
`x ≥ x₀`". It further assumes that `g` is eventually positive, meaning `g x > 0` for all
sufficiently large `x`.

This module is the reusable foundation of that vocabulary. The phrase "for all sufficiently large
`x`" is exactly eventual membership along the filter `atTop`, so the two standing assumptions of the
chapter are the `Prop`-valued predicates `EventuallyDefinedOn l domain` and `EventuallyPositive l g`,
stated over an explicit filter `l` and specialized to `atTop` for the source's `x → ∞`. Later
items of the chapter import this module directly to state `f =O[atTop] g`, `f =Ω`-, `=Θ`-, `=o`-,
and `∼`-type claims under the source's hypotheses.
-/

open Filter

namespace Asymptotics

public section

/-- Total-function specialization retained for existing asymptotic statements.
An ordinary Lean function is defined at every point of its input type. -/
def EventuallyDefined (l : Filter α) (f : α → β) : Prop :=
  ∀ᶠ x in l, f x = f x

/-- An explicit domain contains all sufficiently late points along the filter. -/
@[expose] def EventuallyDefinedOn (l : Filter α) (domain : Set α) : Prop :=
  ∀ᶠ x in l, x ∈ domain

/-- A function `g` is *eventually positive* along a filter `l` when `g x > 0` on an eventual tail
of `l`. This is the source's "`g` is eventually positive, meaning `g x > 0` for all sufficiently
large `x`", read for the filter `atTop` of `x → ∞`. -/
def EventuallyPositive [Zero β] [Preorder β] (l : Filter α) (g : α → β) : Prop :=
  ∀ᶠ x in l, 0 < g x

/-- The defining unfolding of `EventuallyDefined`: `f` is eventually defined along `l` exactly when
`f x = f x` eventually along `l`. -/
theorem eventuallyDefined_iff (l : Filter α) (f : α → β) :
    EventuallyDefined l f ↔ ∀ᶠ x in l, f x = f x :=
  sorry

/-- The defining unfolding of `EventuallyPositive`: `g` is eventually positive along `l` exactly
when `0 < g x` eventually along `l`. This is the normal form into which the predicate rewrites. -/
theorem eventuallyPositive_iff [Zero β] [Preorder β] (l : Filter α) (g : α → β) :
    EventuallyPositive l g ↔ ∀ᶠ x in l, 0 < g x :=
  sorry

/-- Eventual positivity is monotone in the filter: if `g` is eventually positive along `l'` and
`l ≤ l'`, then `g` is eventually positive along `l`. -/
theorem EventuallyPositive.mono [Zero β] [Preorder β] {l l' : Filter α} {g : α → β}
    (h : EventuallyPositive l' g) (hl : l ≤ l') : EventuallyPositive l g :=
  sorry

/-- Eventual definedness is monotone in the filter: if `f` is eventually defined along `l'` and
`l ≤ l'`, then `f` is eventually defined along `l`. -/
theorem EventuallyDefined.mono {l l' : Filter α} {f : α → β}
    (h : EventuallyDefined l' f) (hl : l ≤ l') : EventuallyDefined l f :=
  sorry

/-- The source's literal spelling of eventual positivity as a tail condition on a linear order: `g`
is eventually positive along `atTop` exactly when there is `x₀` with `g x > 0` for every `x ≥ x₀`.
This is the "for some `x₀` and all `x ≥ x₀`" form used in the book. -/
theorem eventuallyPositive_atTop_iff [Zero β] [LinearOrder β] [LinearOrder α] [Nonempty α]
    (g : α → β) :
    EventuallyPositive atTop g ↔ ∃ x₀, ∀ x, x₀ ≤ x → 0 < g x :=
  sorry

/-- The source's literal spelling of eventual definedness as a tail condition: `f` is eventually
defined along `atTop` exactly when there is `x₀` with `f x = f x` for every `x ≥ x₀`. -/
theorem eventuallyDefined_atTop_iff [LinearOrder α] [Nonempty α] (f : α → β) :
    EventuallyDefined atTop f ↔ ∃ x₀, ∀ x, x₀ ≤ x → f x = f x :=
  sorry

/-- Strict eventual positivity implies eventual nonnegativity. -/
theorem eventuallyPositive_eventuallyLE [Zero β] [Preorder β] (l : Filter α) (g : α → β)
    (h : EventuallyPositive l g) : (fun _ : α => (0 : β)) ≤ᶠ[l] g :=
  (show ∀ᶠ x in l, 0 < g x from h).mono fun _ hx ↦ le_of_lt hx

end

end Asymptotics
