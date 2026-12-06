/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Basic

/-!
# Notation 6.1.8: multiplicative translation of Theorem 6.1.2

Shoup, Notation 6.1.8 (§6.1). Multiplicative notation for Theorem 6.1.2: if a group `G` is
written multiplicatively, then for all `a b c x : G`: (i) `a * b = a * c` implies `b = c`;
(ii) `a * x = b` has a unique solution; (iii) `(a * b)⁻¹ = a⁻¹ * b⁻¹`; and
(iv) `(a⁻¹)⁻¹ = a`.

Translation. The ambient group is mathlib's `Group G`, matching the source's "group written
multiplicatively"; the abelian hypothesis of Theorem 6.1.2 is not needed for these clauses.
Clause (i) is exactly mathlib's `mul_left_cancel`, so it is recorded as a labeled canonical
`#check` rather than restated by a redundant alias theorem.
-/

@[expose] public section

universe u

namespace Ch6

/-
Notation 6.1.8 (1): in a group `G`, if `a * b = a * c`, then `b = c`; this is mathlib's
canonical left-cancellation lemma.
-/
#check @mul_left_cancel

/-- Notation 6.1.8 (2): for `a b : G` in a group `G`, the equation `a * x = b` has a unique
solution `x ∈ G`. Multiplicative counterpart of `theorem_6_1_2_add_eq_unique`. -/
theorem theorem_6_1_8_mul_eq_unique {G : Type u} [Group G] (a b : G) :
    ExistsUnique (fun x : G ↦ a * x = b) :=
  sorry

/-- Notation 6.1.8 (3): in a group `G`, the inverse of a product is the product of the inverses
in the source order: `(a * b)⁻¹ = a⁻¹ * b⁻¹`. -/
theorem theorem_6_1_8_mul_inv {G : Type u} [CommGroup G] (a b : G) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ :=
  sorry

/-- Notation 6.1.8 (4): in a group `G`, double inversion is the identity: `(a⁻¹)⁻¹ = a`. -/
theorem theorem_6_1_8_inv_inv {G : Type u} [Group G] (a : G) : a⁻¹⁻¹ = a :=
  sorry

end Ch6

end
