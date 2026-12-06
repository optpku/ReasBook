/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Exercise 2.7.2 (Shoup, Exercise 2.27): a Fermat criterion for primality

Source (Shoup, §2.7): let `n ∈ ℤ` with `n > 1`. Then `n` is prime if and only if
`α ^ (n - 1) = 1` for every non-zero `α ∈ Z_n`.

Translation dictionary: since `n > 1`, the integer `n` is a natural number; the residue ring `Z_n`
is `ZMod n`; a non-zero residue is an element `a : ZMod n` with `a ≠ 0`; and `α ^ (n - 1) = 1` is
the equality `a ^ (n - 1) = 1` in `ZMod n`. The source's remark that for prime `n` the units of
`Z_n` are exactly the non-zero residues is recorded as the companion
`isUnit_iff_neZero_of_prime`.
-/

public section

namespace ZMod

/-- Exercise 2.7.2: for `n > 1`, the integer `n` is prime if and only if every non-zero residue
`a : ZMod n` satisfies `a ^ (n - 1) = 1`. -/
theorem prime_iff_forall_pow_card_sub_one_eq_one (n : ℕ) (h1 : 1 < n) :
    n.Prime ↔ ∀ a : ZMod n, a ≠ 0 → a ^ (n - 1) = 1 := sorry

/-- Exercise 2.7.2 (1): for a prime modulus `n`, every non-zero residue
`a : ZMod n` satisfies `a ^ (n - 1) = 1`. -/
theorem prime_implies_forall_pow_card_sub_one_eq_one (n : ℕ) (hn : n.Prime) (a : ZMod n)
    (ha : a ≠ 0) : a ^ (n - 1) = 1 := sorry

/-- Exercise 2.7.2 (2): for `n > 1`, if every non-zero residue `a : ZMod n` satisfies
`a ^ (n - 1) = 1`, then `n` is prime. -/
theorem prime_of_forall_pow_card_sub_one_eq_one (n : ℕ) (hn : 1 < n)
    (h : ∀ a : ZMod n, a ≠ 0 → a ^ (n - 1) = 1) : n.Prime := sorry

/-- For prime n the equation also holds on the unit group. The converse uses
every nonzero residue, as specified in the exercise. -/
theorem forall_units_pow_card_sub_one_eq_one_of_prime (n : ℕ) (hp : n.Prime) :
    ∀ u : (ZMod n)ˣ, u ^ (n - 1) = 1 := sorry

/-- For a prime modulus `p`, the units of `ZMod p` are exactly the non-zero residues. -/
theorem isUnit_iff_neZero_of_prime (p : ℕ) (hp : p.Prime) (a : ZMod p) :
    IsUnit a ↔ a ≠ 0 := sorry

end ZMod
