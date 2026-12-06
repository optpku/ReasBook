/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Basic

/-!
# The `k`-fold direct power `G^{×k}` of an abelian group

Shoup, Example 6.1.19 (source Example 6.18): if `G = G₁ = ⋯ = G_k`, the `k`-wise direct product of
`G` is denoted `G^{×k}`.

Translation: the direct power `G^{×k}` is the function object `Fin k → G`, written as the
transparent abbreviation `Ch6.powProduct k G` so that it definitionally inherits mathlib's pointwise
`Pi.addCommGroup` structure with no new carrier. The source's componentwise operation, identity
`0 = (0, …, 0)`, and negation `-(a₁, …, a_k) = (-a₁, …, -a_k)` are recovered as the apply-laws
`powProduct_add_apply`, `powProduct_zero`, and `powProduct_neg_apply`.

This module is a reusable foundation: later Chapter 6 items that use the direct-product power
`G^{×k}` (product-power groups, structure results on finite abelian groups) import it directly.
-/

public section

universe u

namespace Ch6

/-- The `k`-fold direct power `G^{×k}` of an abelian group, modeled as the transparent abbreviation
`Ch6.powProduct k G := Fin k → G`. Being transparent, it inherits mathlib's pointwise
`Pi.addCommGroup` structure rather than introducing a new carrier. -/
abbrev powProduct (k : ℕ) (G : Type u) : Type u := Fin k → G

/-- The componentwise operation of the source's direct power, `(a₁, …, a_k) + (b₁, …, b_k) =
(a₁ + b₁, …, a_k + b_k)`, stated at the abbreviation `Ch6.powProduct k G` through mathlib's
`Pi.add_apply`. -/
theorem powProduct_add_apply {k : ℕ} {G : Type u} [AddCommGroup G] (a b : powProduct k G)
    (i : Fin k) :
    (a + b) i = a i + b i :=
  sorry

/-- The identity element of the source's direct power `G^{×k}` is the all-zero tuple
`0 = (0_{G}, …, 0_{G})`, stated as the value-level law `(0 : Ch6.powProduct k G) = fun _ ↦ 0`. -/
theorem powProduct_zero {k : ℕ} {G : Type u} [AddCommGroup G] :
    (0 : powProduct k G) = fun _ ↦ (0 : G) :=
  sorry

/-- The negation of the source's direct power, `-(a₁, …, a_k) = (-a₁, …, -a_k)`, stated at the
abbreviation `Ch6.powProduct k G` through mathlib's `Pi.neg_apply`. -/
theorem powProduct_neg_apply {k : ℕ} {G : Type u} [AddCommGroup G] (a : powProduct k G)
    (i : Fin k) :
    (-a) i = -(a i) :=
  sorry

end Ch6

end
