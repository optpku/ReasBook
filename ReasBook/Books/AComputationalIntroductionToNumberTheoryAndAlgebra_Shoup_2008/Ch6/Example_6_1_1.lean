/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Int.Defs

/-!
# Example 6.1.1: `ℤ` under addition is an abelian group

Shoup, Example 6.1 (§6.1): the set of integers `ℤ` under addition forms an abelian group, with `0`
being the identity and `-a` being the inverse of `a ∈ ℤ`.

Translation dictionary used below:
* the carrier is the type `ℤ`, the operation is `+`, the identity is `0`, and the inverse of `a` is
  `-a`;
* the group structure is mathlib's canonical instance `Int.instAddCommGroup : AddCommGroup ℤ`;
* the identity clause is `zero_add`/`add_zero`, the inverse clause is `add_neg_cancel`/
  `neg_add_cancel` (both at `-a`), and the abelian clause is `add_comm`.

The example only identifies an existing canonical notion, so this file is a check-only
canonical-reuse surface: every check is fully typed at `ℤ`, and no new owner, alias, or instance
is introduced.
-/

/-
Example 6.1.1: the integers `ℤ` under addition form an abelian group, with `0` the identity and
`-a` the inverse of `a`.
-/
#check (Int.instAddCommGroup : AddCommGroup ℤ)
#check (zero_add : ∀ a : ℤ, 0 + a = a)
#check (add_zero : ∀ a : ℤ, a + 0 = a)
#check (add_neg_cancel : ∀ a : ℤ, a + -a = 0)
#check (neg_add_cancel : ∀ a : ℤ, -a + a = 0)
#check (add_comm : ∀ a b : ℤ, a + b = b + a)
