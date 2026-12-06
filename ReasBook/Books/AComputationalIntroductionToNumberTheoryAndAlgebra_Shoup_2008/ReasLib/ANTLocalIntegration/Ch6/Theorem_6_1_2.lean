/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Units.Basic

/-!
# Theorem 6.1.2: elementary identities in an abelian group

Shoup, Theorem 6.3 (§6.1), stored under label Theorem 6.1.2. If `G` is an abelian group written
additively, then for all `a b c : G`: (i) `a + b = a + c` implies `b = c`; (ii) the equation
`a + x = b` has a unique solution in `G`; (iii) `-(a + b) = (-a) + (-b)`; and (iv) `-(-a) = a`.

Translation. The ambient abelian group is mathlib's canonical additive typeclass `AddCommGroup G`,
matching the additive convention of the chapter. Each source clause is stated as its own atomic
theorem; clause (ii) is expressed with `ExistsUnique` (knowledge of existence and uniqueness, not
of a chosen witness). Clause (i) is exactly mathlib's `add_left_cancel`, so it is recorded as a
labeled canonical `#check` rather than restated by a redundant alias theorem.
-/

@[expose] public section

universe u

namespace Ch6

/-
Theorem 6.1.2 (1): in an abelian group `G`, if `a + b = a + c`, then `b = c`; this is
mathlib's canonical left-cancellation lemma.
-/
#check @add_left_cancel

/-- Theorem 6.1.2 (2): for `a b : G` in an abelian group `G`, the equation `a + x = b` has a
unique solution `x ∈ G`. -/
theorem theorem_6_1_2_add_eq_unique {G : Type u} [AddCommGroup G] (a b : G) :
    ExistsUnique (fun x : G ↦ a + x = b) :=
  by
    have hw : a + (b - a) = b := by rw [add_comm, sub_add_cancel]
    exact ⟨b - a, hw, fun x hx => add_left_cancel (hx.trans hw.symm)⟩

/-- Theorem 6.1.2 (3): in an abelian group `G`, the inverse of a sum is the sum of the inverses in
the source order: `-(a + b) = (-a) + (-b)`. -/
theorem theorem_6_1_2_neg_add {G : Type u} [AddCommGroup G] (a b : G) :
    -(a + b) = (-a) + (-b) :=
  by simpa only [add_comm] using (neg_add_rev a b)

/-- Theorem 6.1.2 (4): in an abelian group `G`, double negation is the identity: `-(-a) = a`. -/
theorem theorem_6_1_2_neg_neg {G : Type u} [AddCommGroup G] (a : G) : -(-a) = a :=
  neg_neg a

end Ch6

end
