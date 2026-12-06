/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Lemmas
public import Mathlib.Order.Interval.Set.Defs

public section

/-!
# Exercise 1.1.6: the remainder modulo a negative integer

The source asks: for `a b ∈ ℤ` with `b < 0`, show that `(a mod b) ∈ (b, 0]`.

The book defines `a mod b` for a positive divisor `b` as the unique `r` with
`a = b * q + r` and `0 ≤ r < b`, and extends it to every `b ≠ 0` by the formula
`a mod b = a - b * ⌊a / b⌋`. For `b < 0` this is the *floor* remainder, which in Lean is the
canonical `Int.fmod`: `Int.fdiv x y = ⌊x / y⌋` and `Int.fmod_def` states
`a.fmod b = a - b * a.fdiv b`, exactly the printed formula. Note that `Int.fmod` is *not* the
`%` operator (`Int.emod`): `Int.fmod_eq_emod_of_nonneg` shows they agree only for `0 ≤ b`, and
with `%` the claim is false, e.g. `(12 : ℤ) % (-7) = 5 ∉ (-7, 0]`.

The bounds are the negative-divisor analogues of the core facts `Int.fmod_lt_of_pos` and
`Int.fmod_nonneg_of_pos`, and are already contained in the canonical uniqueness statement
`Int.fdiv_fmod_unique'`, which for `b < 0` yields `b < a.fmod b` and `a.fmod b ≤ 0` together.
-/

namespace Int

/-- Exercise 1.1.6: for `a b : ℤ` with `b < 0`, the book's remainder `(a mod b)` lies in the
half-open interval `(b, 0]`. Here `(a mod b)` is the floor remainder `a.fmod b`, matching the
printed definitional formula `a mod b = a - b * ⌊a / b⌋` (`Int.fmod_def`); it is not the `%`
operator, whose sign convention differs for negative divisors. -/
theorem fmod_mem_Ioc {a b : ℤ} (hb : b < 0) : a.fmod b ∈ Set.Ioc b 0 :=
  sorry

/-- The upper bound in Exercise 1.1.6: for `a b : ℤ` with `b < 0`, the floor remainder is
nonpositive. -/
theorem fmod_nonpos_of_neg {a b : ℤ} (hb : b < 0) : a.fmod b ≤ 0 :=
  sorry

/-- The strict lower bound in Exercise 1.1.6: for `a b : ℤ` with `b < 0`, the floor remainder
is strictly larger than the divisor `b`. -/
theorem lt_fmod_of_neg {a b : ℤ} (hb : b < 0) : b < a.fmod b :=
  sorry

end Int

-- Reuse anchors for the canonical API supporting `Int.fmod_mem_Ioc`.
#check Int.fdiv_fmod_unique'
#check Int.fmod_def
#check Int.fdiv
#check Int.fmod_lt_of_pos
#check Int.fmod_nonneg_of_pos
#check Int.fmod_eq_emod_of_nonneg
#check Set.mem_Ioc
