/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# The group `Map(I, G)` of functions `I → G`

Shoup, Example 6.1.20 (and its accompanying reading `Map(I, G)`): for an abelian group `G` and an
index set `I`, `Map(I, G)` is the set of all functions `I → G`, regarded as a group under the
pointwise operation `(f + g)(i) := f(i) + g(i)`.

Translation: the source's object `Map(I, G)` is modeled by the transparent abbreviation `Ch6.Map`,
which is definitionally the dependent function type `I → G`. Because it is transparent, mathlib's
existing `Pi.addCommGroup` supplies the pointwise abelian-group structure with no new carrier and no
competing instance; the displayed pointwise laws are recovered as apply-lemmas. The source's
"identity is `i ↦ 0_G`" and "`(-f)(i) = -(f(i))`" readings appear as `map_const_zero` and
`pointwise_neg_apply`.

This module is a reusable foundation: the vocabulary `Ch6.Map` is used again by later items of
Chapter 6 (finitely supported `Map#`, the ring `Map(I, R)`, the module `Map(I, M)`, the algebra
`Map(I, E)`), so those items import this module directly instead of the full example file.
-/

public section

universe u v

namespace Ch6

/-- `Map(I, G)` is the set of all functions `f : I → G`, modeled as the transparent
abbreviation `Ch6.Map I G := I → G`. Being transparent, it inherits mathlib's pointwise
`Pi.addCommGroup` structure rather than introducing a new carrier. -/
abbrev Map (I : Type u) (G : Type v) : Type (max u v) := I → G

/-- The source's "set of all functions `I → G`" is the whole function set
`Set.univ : Set (Map I G)`; stated so that later items can use the membership reading without
unfolding the abbreviation. -/
theorem mem_Map_iff {I : Type u} {G : Type v} (f : Map I G) :
    f ∈ (Set.univ : Set (Map I G)) ↔ True :=
  sorry

/-- The pointwise addition displayed by the source, `(f + g)(i) = f(i) + g(i)` for
all `i ∈ I`, stated at the abbreviation `Ch6.Map I G` through mathlib's `Pi.add_apply`. -/
theorem pointwise_add_apply {I : Type u} {G : Type v} [AddCommGroup G] (f g : Map I G) (i : I) :
    (f + g) i = f i + g i :=
  sorry

/-- The source's identity element of `Map(I, G)` is the function mapping each
`i ∈ I` to `0_G`, stated as the value-level law `(0 : Ch6.Map I G) = fun _ ↦ 0`. -/
theorem map_const_zero {I : Type u} {G : Type v} [AddCommGroup G] :
    (0 : Map I G) = fun _ ↦ (0 : G) :=
  sorry

/-- The source's negation `(-f)(i) = -(f(i))` for all `i ∈ I`, stated at the
abbreviation `Ch6.Map I G` through mathlib's `Pi.neg_apply`. -/
theorem pointwise_neg_apply {I : Type u} {G : Type v} [AddCommGroup G] (f : Map I G) (i : I) :
    (-f) i = -(f i) :=
  sorry

end Ch6

end
