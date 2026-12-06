/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Exercise 16.10.7

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*), printed as `Exercise 16.16` in the source:

> Consider a field `F` and its field of rational functions `F(X)`. Let `α ∈ F(X) \ F`. Show that
> `X` is algebraic over `F(α)`, and that `α` is transcendental over `F`.

Here `F(X)` is mathlib's `RatFunc F` written with the scoped notation `F⟮X⟯`, the base-field
embedding `F ↪ F⟮X⟯` is `RatFunc.C` (so the hypothesis `α ∉ F` becomes `¬∃ c : F, α = RatFunc.C c`),
and the simple extension `F(α)` is the bundled intermediate field `F⟮α⟯ = adjoin F {α}`.

Both clauses are owned by mathlib's `RatFunc` API: `RatFunc.isAlgebraic_adjoin_simple_X` and
`RatFunc.transcendental_of_ne_C`. The declarations below are the source-faithful specializations
with an explicit field parameter `F`, following the `Ch16/Exercise_16_10_4.lean` convention.
-/

@[expose] public section

open scoped RatFunc IntermediateField

open Polynomial IntermediateField

namespace Ch16

noncomputable section

universe u

/-- Exercise 16.10.7 (1): for a field `F` and `α ∈ F(X) \ F`, i.e. `¬∃ c : F, α = RatFunc.C c`,
the indeterminate `X` is algebraic over the simple extension `F(α) = F⟮α⟯`. This is the
specialization to `F⟮α⟯` of the mathlib owner `RatFunc.isAlgebraic_adjoin_simple_X`. -/
theorem isAlgebraic_X_over_adjoin_ratFunc (F : Type u) [Field F] (α : RatFunc F)
    (hα : ¬∃ c : F, α = RatFunc.C c) : IsAlgebraic F⟮α⟯ (RatFunc.X : RatFunc F) :=
  RatFunc.isAlgebraic_adjoin_simple_X α hα

/-- Exercise 16.10.7 (2): for a field `F` and `α ∈ F(X) \ F`, i.e. `¬∃ c : F, α = RatFunc.C c`,
the element `α` is transcendental over `F`. This is the mathlib owner
`RatFunc.transcendental_of_ne_C` with an explicit field parameter. -/
theorem transcendental_ratFunc_of_not_mem_base (F : Type u) [Field F] (α : RatFunc F)
    (hα : ¬∃ c : F, α = RatFunc.C c) : Transcendental F α :=
  RatFunc.transcendental_of_ne_C α hα

end

end Ch16

-- The complete source types of the two clauses.

universe u

/- Exercise 16.10.7 (1) -/
#check (Ch16.isAlgebraic_X_over_adjoin_ratFunc :
  ∀ (F : Type u) [Field F] (α : RatFunc F),
    (¬∃ c : F, α = RatFunc.C c) → IsAlgebraic F⟮α⟯ (RatFunc.X : RatFunc F))

/- Exercise 16.10.7 (2) -/
#check (Ch16.transcendental_ratFunc_of_not_mem_base :
  ∀ (F : Type u) [Field F] (α : RatFunc F),
    (¬∃ c : F, α = RatFunc.C c) → Transcendental F α)
