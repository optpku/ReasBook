/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Ring.Divisibility.Basic

/-!
# Bounds and congruences forcing a sum of two squares

Let `n` be nonzero and `r, t` integers. If `n` divides `r ^ 2 + t ^ 2` and
`0 < r ^ 2 + t ^ 2 < 2 * n`, then the only multiple of `n` strictly between `0` and `2 * n` is `n`
itself, so `r ^ 2 + t ^ 2 = n`.

This is combined with the congruence chain obtained by squaring `r ≡ b * t [ZMOD n]` and using
`b ^ 2 ≡ -1 [ZMOD n]`: then `r ^ 2 ≡ b ^ 2 * t ^ 2 ≡ -t ^ 2 [ZMOD n]`, equivalently
`n ∣ r ^ 2 + t ^ 2`. Both statements are stated for an arbitrary integer modulus; no primality is
needed.
-/

public section

namespace Int

/-- If `n ∣ r ^ 2 + t ^ 2` and `0 < r ^ 2 + t ^ 2 < 2 * n`, then `r ^ 2 + t ^ 2 = n`. -/
theorem sq_add_sq_eq_of_dvd_of_lt_two_mul (r t n : ℤ) (hdiv : n ∣ r ^ 2 + t ^ 2)
    (hpos : 0 < r ^ 2 + t ^ 2) (hlt : r ^ 2 + t ^ 2 < 2 * n) : r ^ 2 + t ^ 2 = n :=
  sorry

/-- If `b ^ 2 ≡ -1 [ZMOD n]` and `r ≡ b * t [ZMOD n]`, then `r ^ 2 ≡ -t ^ 2 [ZMOD n]`. -/
theorem sq_modEq_neg_sq_of_modEq_neg_one {n : ℤ} (b r t : ℤ) (hb : b ^ 2 ≡ -1 [ZMOD n])
    (h : r ≡ b * t [ZMOD n]) : r ^ 2 ≡ -t ^ 2 [ZMOD n] :=
  sorry

end Int

end
