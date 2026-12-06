/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Exercise 2.7.7 (Shoup, Exercise 2.32): an alternative proof of Fermat's little theorem

Source: (a) for every prime `p` and every integer `a`,
`(a + 1) ^ p ≡ a ^ p + 1 (mod p)`; (b) derive Fermat's little theorem from (a).

Part (a) is the integer congruence `Int.ModEq (p : ℤ)`, matching the source's
quantifier `a : ℤ`. The source's integer conclusion for (b) is the existing mathlib
owner `Int.ModEq.pow_prime_eq_self`.

Statements only; every proof body is `:= sorry`.
-/

namespace Int.ModEq

public section

/-- Exercise 2.7.7 (1): for every prime `p` and every integer `a`, the freshmen's-dream
binomial congruence `(a + 1) ^ p ≡ a ^ p + 1 (mod p)` holds. -/
theorem add_one_pow_prime_eq (p : ℕ) (hp : p.Prime) (a : ℤ) :
    (a + 1) ^ p ≡ a ^ p + 1 [ZMOD (p : ℤ)] :=
  sorry

/-- Natural-number companion: the same congruence restricted to `a : ℕ`. -/
theorem add_one_pow_nat_eq (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ p ≡ a ^ p + 1 [ZMOD (p : ℤ)] :=
  sorry

end

end Int.ModEq

-- Exercise 2.7.7 (2): Fermat's little theorem at the source's integer generality, recorded
-- through the canonical mathlib owner.
#check (Int.ModEq.pow_prime_eq_self :
  ∀ {p : ℕ}, Nat.Prime p → ∀ a : ℤ, a ^ p ≡ a [ZMOD p])
