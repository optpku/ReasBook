/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Basic

/-!
# Notation 6.1.2: additive notation

When an abelian group `G` is written additively, with `+` as the group operation, the identity
element is denoted `0` (or `0_G` when the group is clear from context) and is called the zero
element; the inverse of `a` is denoted `-a`; and `a - b` denotes `a + (-b)`.

These are mathlib's standard additive notations on an `AddCommGroup G`, so this item only
identifies canonical notation and the defining laws. No new notation, alias, or owner is
introduced.
-/

public section

universe u

/- Notation 6.1.2. Additive notation for an abelian group: under `[AddCommGroup G]`, `0` is
the identity element with `a + 0 = a` and `0 + a = a`; `-a` is the inverse with `a + (-a) = 0`
and `(-a) + a = 0`; and `a - b` abbreviates `a + (-b)`, as recorded by `sub_eq_add_neg`. -/
#check (
  ∀ (G : Type u) [AddCommGroup G],
    (∀ a : G, a + 0 = a) ∧
      (∀ a : G, 0 + a = a) ∧
        (∀ a : G, a + -a = 0) ∧
          (∀ a : G, -a + a = 0) ∧ (∀ a b : G, a - b = a + -b) :
  Prop)

end

public section
namespace Ch6
theorem notation_6_1_2_identity_inverse_subtraction {G : Type u} [AddCommGroup G]
    (a b : G) :
    a + 0 = a ∧ 0 + a = a ∧ a + -a = 0 ∧ -a + a = 0 ∧ a - b = a + -b :=
  ⟨add_zero a, zero_add a, add_neg_cancel a, neg_add_cancel a, sub_eq_add_neg a b⟩
end Ch6
end
