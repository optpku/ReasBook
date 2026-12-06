/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_7_1_Digits
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Proposition 4.7.1 (source §4.6.1): the tail of the decimal expansion after `e` digits

Source (`Ch4 §4.6.1`): for `z = s / t` with decimal expansion `z₁ z₂ z₃ ⋯` and `e : ℕ`, the
scaled number splits as `10 ^ e z = ⌊10 ^ e z⌋ + r / t` with `r = 10 ^ e s mod t`, where the
integer part is the first `e` digits and the remainder `r / t` is the tail `0.z_{e+1} z_{e+2} ⋯`.

The analytic content is concentrated in `Int.fract`: the remainder `r / t` is exactly the
fractional part of `10 ^ e (s / t)`, and the truncated value is exactly `highDigits s t e`.
-/

namespace DecimalExpansion

/-- The tail `r / t` of the decimal expansion of `z = s / t` after `e` digits, with
`r = 10 ^ e * s mod t` (the source's `r / t ∈ [0,1)` in (4.21)). -/
public def tail (s t e : ℕ) : ℚ :=
  ((10 ^ e * s % t : ℕ) : ℚ) / t

/-- The tail `r / t` of the decimal expansion after `e` digits is the fractional part of the
scaled rational `10 ^ e (s / t)`. -/
public theorem tail_eq_fract (s t e : ℕ) (hst : s < t) :
    tail s t e = Int.fract ((10 : ℚ) ^ e * s / t) :=
  sorry

/-- Proposition 4.7.1 (1): equation (4.20). The integer part `⌊10 ^ e z⌋` of the scaled number
`z = s / t` is the integer formed by the first `e` digits, i.e. `highDigits s t e`. -/
public theorem prop_4_7_1_floor_digits (s t e : ℕ) (hst : s < t) :
    ⌊((10 : ℚ) ^ e * s / t)⌋ = (highDigits s t e : ℤ) :=
  sorry

/-- Proposition 4.7.1 (2): the source's parenthetical `r / t ∈ [0,1)` for the tail
`r = 10 ^ e s mod t` of the expansion after `e` digits. -/
public theorem prop_4_7_1_tail_mem_Ico (s t e : ℕ) (hst : s < t) :
    0 ≤ tail s t e ∧ tail s t e < 1 :=
  sorry

/-- Proposition 4.7.1 (3): equation (4.21). The tail `(10 ^ e s mod t) / t` is the
fractional part of `10 ^ e z` with `z = s / t`. -/
public theorem prop_4_7_1_fract_eq_remainder (s t e : ℕ) (hst : s < t) :
    Int.fract ((10 : ℚ) ^ e * s / t) = tail s t e :=
  sorry

/-- Proposition 4.7.1 (4): the source's division step
`10 ^ e z = ⌊10 ^ e z⌋ + r / t`. -/
public theorem prop_4_7_1_scaled_decomposition (s t e : ℕ) (hst : s < t) :
    (10 : ℚ) ^ e * s / t = ⌊((10 : ℚ) ^ e * s / t)⌋ + tail s t e :=
  sorry

/-- The first e decimal digits, concatenated, give the integer part in (4.20). -/
public theorem prop_4_7_1_highDigits_eq_digitsValue (s t e : ℕ) (hst : s < t) :
    highDigits s t e = digitsValue s t e :=
  sorry

/-- The i-th digit of the remainder fraction is the (e+i)-th original digit in (4.21). -/
public theorem prop_4_7_1_tail_digit (s t e i : ℕ) (hst : s < t) (hi : 1 ≤ i) :
    digits (10 ^ e * s % t) t i = digits s t (e + i) :=
  sorry

end DecimalExpansion
