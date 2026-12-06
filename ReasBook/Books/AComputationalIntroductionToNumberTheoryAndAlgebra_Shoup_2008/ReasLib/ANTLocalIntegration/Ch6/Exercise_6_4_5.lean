/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Exercise 6.4.5: coordinate projections from a finite product of abelian groups

Shoup, Exercise 6.26 (carried under this item's label `Exercise 6.4.5`): if `G_1, …, G_k` are
abelian groups, then for each `i = 1, …, k` the projection
`π_i : G_1 × ⋯ × G_k → G_i`, `(a_1, …, a_k) ↦ a_i`, is a surjective group homomorphism.

Translation. The ordered family `G_1, …, G_k` is `G : Fin k → Type u` with a pointwise abelian
group structure, and the product `G_1 × ⋯ × G_k` is the dependent function type
`(j : Fin k) → G j`. The projection is Mathlib's bundled additive homomorphism
`Pi.evalAddMonoidHom G i`; the displayed coordinate formula is `exercise_6_4_5_apply`, and
surjectivity is witnessed by `Pi.single i a` (`a` at coordinate `i`, `0` elsewhere).
-/

public section

universe u

namespace Ch6

/-- Exercise 6.4.5: for abelian groups `G_1, …, G_k` and each `i`, the coordinate projection
`π_i : G_1 × ⋯ × G_k → G_i`, `(a_1, …, a_k) ↦ a_i`, is a surjective group homomorphism. The
homomorphism is the bundled `Pi.evalAddMonoidHom G i` and surjectivity is
`Function.Surjective` of its underlying function. -/
theorem exercise_6_4_5 {k : ℕ} (G : Fin k → Type u) [∀ i, AddCommGroup (G i)]
    (i : Fin k) : Function.Surjective (Pi.evalAddMonoidHom G i) :=
  sorry

/-- The coordinate projection sends `(a_1, …, a_k)` to `a_i`, i.e.
`(Pi.evalAddMonoidHom G i) a = a i`. -/
theorem exercise_6_4_5_apply {k : ℕ} (G : Fin k → Type u) [∀ i, AddCommGroup (G i)]
    (i : Fin k) (a : (j : Fin k) → G j) :
    (Pi.evalAddMonoidHom G i) a = a i :=
  sorry

/-- The image of the coordinate projection is the whole coordinate group `G_i`, i.e.
`(Pi.evalAddMonoidHom G i).range = ⊤`. -/
theorem exercise_6_4_5_range {k : ℕ} (G : Fin k → Type u) [∀ i, AddCommGroup (G i)]
    (i : Fin k) : (Pi.evalAddMonoidHom G i).range = ⊤ :=
  sorry

end Ch6

end
