/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

public section

/-!
# Definition 2.2.2: congruence relation

Definition 2.2.2: the relation `a ≡ b (mod n)` is called a *congruence relation*, or simply a
*congruence*. The canonical owner is the unbundled mathlib proposition `Int.ModEq n a b`,
written `a ≡ b [ZMOD n]`; no duplicate alias is introduced.
-/

/- Definition 2.2.2: the relation `a ≡ b (mod n)` is called a congruence relation, or simply a
congruence. The canonical integer congruence relation is `Int.ModEq`. -/
#check (Int.ModEq : ℤ → ℤ → ℤ → Prop)
