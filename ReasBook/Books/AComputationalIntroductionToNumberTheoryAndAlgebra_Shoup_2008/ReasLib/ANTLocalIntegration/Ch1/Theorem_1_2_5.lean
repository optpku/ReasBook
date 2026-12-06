/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Int.Basic

/-!
# Theorem 1.2.5: primes dividing a product in `ℤ`

The source states: "Let `p` be prime, and let `a, b ∈ ℤ`. Then `p ∣ a * b` implies that `p ∣ a`
or `p ∣ b`." Primality is recorded on `ℕ` (`Nat.Prime p`) with the divisor compared in `ℤ`
(`(p : ℤ)`), matching the canonical mathlib owner `Int.Prime.dvd_mul'` (whose `#check` appears at
the end of the file). The labelled theorem below is the source-faithful statement; its proof is
deferred to the proof stage.
-/

public section

namespace Int

/-- Theorem 1.2.5: if `p` is a prime and `p ∣ a * b` for integers `a`, `b`, then `p ∣ a` or
`p ∣ b`. -/
theorem prime_dvd_mul_or (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) :
    (p : ℤ) ∣ a * b → (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b :=
  Int.Prime.dvd_mul' hp

end Int

end

-- Theorem 1.2.5, canonical mathlib form: the general statement over integers that the labelled
-- theorem above names.
#check Int.Prime.dvd_mul'
