/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Group.Nat.Units

/-!
# Example 6.1.3: `ℕ` under addition is not an abelian group

Shoup, Example 6.3 (carried under this item's label `Example 6.1.3`): the non-negative integers
under addition do not form an abelian group, since additive inverses do not exist for any positive
integer. The chapter works additively, so the source's "abelian group" is the bundled typeclass
`AddCommGroup ℕ` from Definition 6.1.1.

Translation. Bare existence of an `AddCommGroup ℕ` structure is not the source claim: `ℕ` can be
transported from `ℤ` to carry a different group addition. The main statement therefore fixes the
canonical addition `Nat.instAddMonoid` and asserts that no additive commutative group structure has
that same addition. The obstruction is the source's own reason: a positive natural `n` has no
`y : ℕ` with `n + y = 0`. In mathlib's canonical language, elements with an additive inverse are
the additive units `IsAddUnit n`, and `Nat.isAddUnit_iff` identifies these with `n = 0`.
-/

public section

/-- Example 6.1.3: the non-negative integers `ℕ` under the usual addition do not form an abelian
group: no `AddCommGroup ℕ` structure restricts to the canonical monoid `Nat.instAddMonoid`. -/
theorem not_addCommGroup :
    ¬ ∃ inst : AddCommGroup ℕ, inst.toAddMonoid = Nat.instAddMonoid := sorry

/-- Example 6.1.3: additive inverses do not exist for positive integers; no natural number `y`
satisfies `n + y = 0` when `0 < n`. -/
theorem nat_no_additive_inverse {n : ℕ} (hn : 0 < n) : ¬ ∃ y : ℕ, n + y = 0 := sorry

/-- Example 6.1.3: no positive natural number is an additive unit, matching the failure of
inverses in `(ℕ, +)`; via `Nat.isAddUnit_iff` the additive units of `ℕ` are exactly `0`. -/
theorem nat_not_isAddUnit_positive {n : ℕ} (hn : 0 < n) : ¬ IsAddUnit n := sorry

end
