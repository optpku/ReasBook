/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

/-!
# Congruence after multiplication on the right

If `c` is a multiple of `m`, then any congruence `a c ≡ b c (mod m)` propagates to `a d ≡ b d (mod m)`
for every `d` that is also a multiple of `m`. The two hypotheses cover the two ways a coordinate
argument is discharged: either the common multiplier is itself divisible by the modulus, or the
congruence holds before multiplying.
-/

public section

namespace Int.ModEq

/-- Given `m ∣ c` and `a c ≡ b c (mod m)`, or given `m ∣ d`, we get `a d ≡ b d (mod m)`.
In the first case both products `a c` and `b c` are multiplied by the multiple `d`; in the second
case both products are multiplies of `m`. -/
theorem mul_right_of_dvd_or_modEq_of_modEq {a b c d m : ℤ}
    (hcd : m ∣ c) (hdd : m ∣ d) (hcong : a * c ≡ b * c [ZMOD m]) :
    a * d ≡ b * d [ZMOD m] :=
  sorry

end Int.ModEq
