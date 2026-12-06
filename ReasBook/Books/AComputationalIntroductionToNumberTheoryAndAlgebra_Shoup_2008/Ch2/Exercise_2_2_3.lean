/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

public section

/-!
# Exercise 2.2.3: congruence transfers to a divisor of the modulus

Let `a b n n' : ℤ` with `n > 0`, `n' > 0`, and `n' ∣ n`. The source shows that if
`a ≡ b (mod n)` then `a ≡ b (mod n')`.

The mathematics is already owned by mathlib as `Int.ModEq.of_dvd`, which for arbitrary integral
moduli `m, n` sends `m ∣ n` and `a ≡ b [ZMOD n]` to `a ≡ b [ZMOD m]`; positivity of the moduli is
not needed. This file therefore records the canonical reuse by a labeled `#check` of the
complete transfer type and adds a concrete instance of the transfer.
-/

namespace Int.ModEq

variable {a b n n' : ℤ}

/- Exercise 2.2.3: if `n' ∣ n` and `a ≡ b [ZMOD n]`, then `a ≡ b [ZMOD n']`. -/
#check (Int.ModEq.of_dvd (m := n') (n := n) (a := a) (b := b)
  : n' ∣ n → a ≡ b [ZMOD n] → a ≡ b [ZMOD n'])

end Int.ModEq

-- Concrete instance of the transfer: `7 ∣ 21`, so congruence mod `21` descends to congruence
-- mod `7`; here `10 ≡ 31 (mod 21)` since `21` divides `31 - 10 = 21`, hence `10 ≡ 31 (mod 7)`.
example : (10 : ℤ) ≡ 31 [ZMOD 7] :=
  Int.ModEq.of_dvd ⟨3, by decide⟩ (by decide : (10 : ℤ) ≡ 31 [ZMOD 21])
