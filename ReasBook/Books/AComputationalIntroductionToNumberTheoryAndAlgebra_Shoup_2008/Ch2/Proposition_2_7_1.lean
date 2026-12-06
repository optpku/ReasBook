/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Int.ModEq

/-
Proposition 2.7.1: Fermat's little theorem in congruence language.

For every prime `p` and every integer `a` we have `a ^ p ≡ a (mod p)`. This is exactly the
mathlib theorem `Int.ModEq.pow_prime_eq_self`; the residue-class form of the same fact is
`ZMod.fermat_pow_card` (Theorem 2.7.3, `Ch2/Theorem_2_7_3.lean`), and the divisibility form is
`Int.prime_dvd_pow_self_sub`.
-/

public section

-- Proposition 2.7.1: for every prime `p` and every integer `a`, `a ^ p ≡ a [ZMOD p]`,
-- checked at full source generality through the canonical mathlib owner.
#check (Int.ModEq.pow_prime_eq_self :
  ∀ {p : ℕ}, Nat.Prime p → ∀ a : ℤ, a ^ p ≡ a [ZMOD p])

-- Proposition 2.7.1, divisibility form: `p ∣ a ^ p - a` for `p` prime.
#check Int.prime_dvd_pow_self_sub

end
