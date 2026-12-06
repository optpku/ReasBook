/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD

/-!
# Theorem 1.2.4: Euclid's lemma for integers

For integers `a`, `b`, `c`, if `c ∣ a * b` and `Int.gcd a c = 1`, then `c ∣ b`.
Mathlib's `Int.dvd_of_dvd_mul_left_of_gcd_one` is the canonical anchor; the declaration below
keeps the source's labeling, object order, and normalized gcd condition as a thin bridge.
-/

public section

namespace Int

/-- Theorem 1.2.4: if `c` divides `a * b` and `gcd(a, c) = 1`, then `c` divides `b`. -/
theorem dvd_of_dvd_mul_of_gcd_eq_one {a b c : ℤ} (hdiv : c ∣ a * b) (hcop : Int.gcd a c = 1) :
    c ∣ b := by
  exact Int.dvd_of_dvd_mul_left_of_gcd_one (c := a)
    (by simpa only [mul_comm] using hdiv)
    ((Int.gcd_comm c a).trans hcop)

end Int

-- The canonical Mathlib form underlying Theorem 1.2.4.
#check (Int.dvd_of_dvd_mul_left_of_gcd_one :
  ∀ {a b c : ℤ}, a ∣ b * c → a.gcd c = 1 → a ∣ b)

end
