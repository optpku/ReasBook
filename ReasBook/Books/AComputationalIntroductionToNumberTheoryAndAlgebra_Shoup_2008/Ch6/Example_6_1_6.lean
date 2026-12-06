/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Rat

/-!
# Example 6.1.6: `ℚ = {a/b : a b ∈ ℤ, b ≠ 0}` under addition is an abelian group

Shoup, Example 6.6 (§6.1): the set of rational numbers
`ℚ = {a/b : a b ∈ ℤ, b ≠ 0}` under addition forms an abelian group, with `0` being the
identity and `(-a)/b` being the inverse of `a/b`.

Translation dictionary used below:
* the source's carrier `ℚ` is mathlib's `Rat`;
* the fraction notation `a/b` (with `a b : ℤ`) is `Rat.divInt a b`, displayed `a /. b`;
* addition, `0`, and negation are the `Rat` operations, and the group structure is mathlib's
  canonical instance `AddCommGroup ℚ` (`Rat.addCommGroup`).

The "abelian group" clause and its identity/inverse facts are not reproved. The source's
presentation is recorded as the labeled check-only bridge below, bound directly to the
canonical mathlib owners.
-/

public section

open Rat

/- Example 6.1.6: the rational numbers `ℚ = {a/b : a b ∈ ℤ, b ≠ 0}` under addition form an
abelian group, with `0` the identity and `(-a)/b` the inverse of `a/b`. -/
#check Rat.addCommGroup
#check Rat.divInt
#check Rat.num_divInt_den
#check Rat.den_ne_zero
#check Rat.zero_divInt
#check Rat.neg_divInt
#check @add_comm ℚ
#check @add_assoc ℚ
#check @add_neg_cancel ℚ

end
