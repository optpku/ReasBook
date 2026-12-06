/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Basic

/-!
# Notation 6.1.5: additive notation for a generic abelian group

Shoup, Notation 6.1.5 (§6.1): if an abelian group `G` is written additively, using `+` as the
group operation, then the identity element is denoted `0_G` (or just `0` when `G` is clear from
context) and is also called the zero element; the inverse of `a ∈ G` is denoted `-a`; and for
`a, b ∈ G`, the difference `a - b` denotes `a + (-b)`.

Translation: this is the specific choice of notation on the ambient structure `AddCommGroup G`
identified in Definition 6.1.1. The identity is `0`, with the characterizing laws `zero_add` and
`add_zero`; the inverse is `Neg.neg`, characterized by `add_neg_cancel` and `neg_add_cancel`; and
subtraction is the binary operation `HSub.hSub`, determined by `sub_eq_add_neg : a - b = a + -b`.

Each clause only identifies existing canonical notation, so this item is a labeled `#check`
block: no new owner, alias, or notation is introduced. Theorem 6.3 (`a + b = a + c → b = c`,
unique solvability of `a + x = b`, and the negated-sum/negated-inverse identities) is a separate
later item and is not encoded here.
-/

public section

universe u

-- Notation 6.1.5 (1): under `[AddCommGroup G]`, the identity element `0_G` is the canonical
-- additive zero `0`, characterized by `0 + a = a` and `a + 0 = a`.
#check (
  ∀ (G : Type u) [AddCommGroup G],
    (∀ a : G, 0 + a = a) ∧
      (∀ a : G, a + 0 = a) :
  Prop)

-- Notation 6.1.5 (2): the inverse of `a` is the canonical additive negation `-a`,
-- characterized by `a + -a = 0` and `-a + a = 0`.
#check (
  ∀ (G : Type u) [AddCommGroup G],
    (∀ a : G, a + -a = 0) ∧ (∀ a : G, -a + a = 0) :
  Prop)

-- Notation 6.1.5 (3): the difference `a - b` denotes `a + (-b)` for `a b : G`, as recorded by
-- `sub_eq_add_neg`.
#check (
  ∀ (G : Type u) [AddCommGroup G], ∀ a b : G, a - b = a + -b :
  Prop)

end
