/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Basic

/-!
# Definition 6.1.1: abelian groups

Shoup, Definition 6.1 (§6.1): an abelian group is a set `G` together with a binary operation `⋆` on
`G` such that

(i) `a ⋆ (b ⋆ c) = (a ⋆ b) ⋆ c` for all `a b c : G` (associativity);
(ii) there exists `e : G` (the identity element) with `a ⋆ e = a = e ⋆ a` for all `a : G`;
(iii) for every `a : G` there exists `a' : G` (the inverse of `a`) with
`a ⋆ a' = e = a' ⋆ a`;
(iv) `a ⋆ b = b ⋆ a` for all `a b : G` (commutativity).

This source notion is exactly mathlib's canonical bundled typeclass `AddCommGroup G`, which extends
`AddGroup G` (clauses (i)–(iii)) and `AddCommMonoid G` (clause (iv)); the chapter works additively,
so the identity is `0_G`, the inverse of `a` is `-a`, and the operation is `+`. Following the
decision ladder, this item only identifies an existing canonical notion, so the primary surface is
the labeled `#check` block below (no new owner, alias, or wrapper is introduced).
-/

public section

universe u

-- Definition 6.1.1: an abelian group `G` is a set with an associative binary operation `⋆`
-- (clause (i)), an identity element `e` with `a ⋆ e = a = e ⋆ a` (clause (ii)), inverses `a'` with
-- `a ⋆ a' = e = a' ⋆ a` (clause (iii)), and a commutative operation `a ⋆ b = b ⋆ a` (clause (iv)).
-- The chapter works additively, so `⋆` is `+`, the identity `e` is `0_G`, and the inverse of `a` is
-- `-a`. This is exactly mathlib's canonical bundled typeclass `AddCommGroup G`, and each source
-- clause is one of its fields/lemmas:
--   * (i)   `(a + b) + c = a + (b + c)`  ↔ `add_assoc`;
--   * (ii)  `a + 0 = a = 0 + a`          ↔ `add_zero` and `zero_add`;
--   * (iii) `a + (-a) = 0 = (-a) + a`    ↔ `add_neg_cancel` and `neg_add_cancel`;
--   * (iv)  `a + b = b + a`              ↔ `add_comm`.
#check @AddCommGroup
#check @add_assoc
#check @zero_add
#check @add_zero
#check @neg_add_cancel
#check @add_neg_cancel
#check @add_comm

end
