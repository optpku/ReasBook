/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Exercise 16.10.8

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*):

> Let `E` be an extension field of a field `F`. Suppose `α ∈ E` is transcendental over `F`, and
> that `E` is algebraic over `F(α)`. Show that for every `β ∈ E`, `β` is transcendental over `F`
> if and only if `E` is algebraic over `F(β)`.

The simple extension `F(α)` is mathlib's bundled intermediate field `F⟮α⟯ = adjoin F {α}`, and
transcendentality is mathlib's `Transcendental F α` (the negation of `IsAlgebraic F α`). Thus the
statement is the equivalence `Transcendental F β ↔ Algebra.IsAlgebraic F⟮β⟯ E`, assembled from two
canonical tower steps (`Algebra.IsAlgebraic.trans` and `Algebra.IsAlgebraic.isAlgebraic_iff`)
together with the hypothesis `Algebra.IsAlgebraic F⟮α⟯ E`.
-/

@[expose] public section

open scoped IntermediateField

open IntermediateField

namespace Algebra.IsAlgebraic

/-- Core simple-extension equivalence: `E` is algebraic over the simple extension `F⟮β⟯` precisely
when `β` is transcendental over `F`. -/
theorem adjoinSimple_transcendental_iff (F E : Type u) [Field F] [Field E] [Algebra F E]
    (α : E) (hα : Transcendental F α) (h : Algebra.IsAlgebraic F⟮α⟯ E) (β : E) :
    Transcendental F β ↔ Algebra.IsAlgebraic F⟮β⟯ E := sorry

/-- Forward direction: if `α` is transcendental over `F`, `E` is algebraic over `F⟮α⟯`, and `β` is
transcendental over `F`, then `E` is algebraic over `F⟮β⟯`. -/
theorem transcendental_adjoinSimple_of_isAlgebraic (F E : Type u) [Field F] [Field E] [Algebra F E]
    (α : E) (hα : Transcendental F α) (h : Algebra.IsAlgebraic F⟮α⟯ E) (β : E)
    (hβ : Transcendental F β) : Algebra.IsAlgebraic F⟮β⟯ E := sorry

/-- Reverse direction: if `α` is transcendental over `F`, `E` is algebraic over `F⟮α⟯`, and `E` is
algebraic over `F⟮β⟯`, then `β` is transcendental over `F`. -/
theorem transcendental_of_isAlgebraic_adjoinSimple (F E : Type u) [Field F] [Field E]
    [Algebra F E] (α : E) (hα : Transcendental F α) (h : Algebra.IsAlgebraic F⟮α⟯ E) (β : E)
    (hβ : Algebra.IsAlgebraic F⟮β⟯ E) : Transcendental F β := sorry

end Algebra.IsAlgebraic

/-- Exercise 16.10.8: let `E` be an extension field of `F`, let `α ∈ E` be transcendental over `F`
with `E` algebraic over `F(α)`. Then for every `β ∈ E`, `β` is transcendental over `F` if and only
if `E` is algebraic over `F(β)`. -/
theorem Ch16.Exercise_16_10_8 (F E : Type u) [Field F] [Field E] [Algebra F E] (α : E)
    (hα : Transcendental F α) (h : Algebra.IsAlgebraic F⟮α⟯ E) (β : E) :
    Transcendental F β ↔ Algebra.IsAlgebraic F⟮β⟯ E := sorry
