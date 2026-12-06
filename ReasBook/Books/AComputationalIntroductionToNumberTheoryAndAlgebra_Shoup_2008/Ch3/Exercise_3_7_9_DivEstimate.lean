/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-!
# The three-digit-over-two-digit quotient-digit estimate (Fig. 3.1, line 4, unnormalized)

Reusable foundation for `Ch3/Exercise_3_7_9.lean` (source Exercise 3.7.9, §3.3.4 Division with
remainder). Running the Fig. 3.1 division-with-remainder algorithm for digit length `ℓ > 1`
*without* normalizing `b`, line 4 estimates the quotient digit `qᵢ` from the three highest block
digits and the two highest divisor digits,

`qᵢ ← ⌊(r_{i+ℓ} B^2 + r_{i+ℓ-1} B + r_{i+ℓ-2}) / (b_{ℓ-1} B + b_{ℓ-2})⌋`,

in place of the normalized single-high-digit estimate `Ch3.divRemQuotient`.

The reusable non-`Prop` data owner is `Ch3.divEstimateDigits`, the deterministic `ℕ`-valued
estimator `divEstimateDigits B u v w y1 y0 = (u * B^2 + v * B + w) / (y1 * B + y0)` on the three
high block digits `u, v, w` and the two high divisor digits `y1, y0`. Because the source
computes this estimate directly from the running block and the divisor, `divEstimateDigits_eq_div`
records its value in the block form `(N / K) / (b / K)` whenever the block and divisor decompose as
`N = M * K + T`
and `b = Y * K + s` with `T < K` and `s < K`, and `divEstimateDigits_digits` reads the digits
off the canonical base-`B` representations `Int.baseBDigits` of `N` and `b`. Each companion is
`Prop`-valued and left as a proof obligation; the estimator itself is concrete data.
-/

public section

namespace Ch3

/-- The Fig. 3.1 line-4 quotient-digit estimate for the unnormalized three-digit-over-two-digit
case: given the three highest digits `u, v, w` of the running block and the two highest digits
`y1, y0` of the divisor, `divEstimateDigits B u v w y1 y0` is the source's quantity
`⌊(r_{i+ℓ} B^2 + r_{i+ℓ-1} B + r_{i+ℓ-2}) / (b_{ℓ-1} B + b_{ℓ-2})⌋`, i.e.
`(u * B^2 + v * B + w) / (y1 * B + y0)`. It is a plain computable `ℕ`-valued function. -/
def divEstimateDigits (B u v w y1 y0 : ℕ) : ℕ :=
  (u * B ^ 2 + v * B + w) / (y1 * B + y0)

/-- Defining unfolding of `Ch3.divEstimateDigits`: the estimate is
`(u * B^2 + v * B + w) / (y1 * B + y0)`. -/
theorem divEstimateDigits_def (B u v w y1 y0 : ℕ) :
    divEstimateDigits B u v w y1 y0 = (u * B ^ 2 + v * B + w) / (y1 * B + y0) :=
  sorry

/-- Block-form value of `Ch3.divEstimateDigits`: when the running block is
`N = M * K + T` with tail `T < K` and the divisor is `b = Y * K + s` with tail `s < K`, for
`1 ≤ K` the two-digit estimate `(u * B^2 + v * B + w) / (y1 * B + y0)` is the block quotient
`(N / K) / (b / K)`. Here `M = u * B^2 + v * B + w` is the value of the three high block digits and
`Y = y1 * B + y0` is the value of the two high divisor digits, so this is the source's line-4
estimate read directly off the running block `(r_{i+ℓ} ⋯ r_i)_B` and the current divisor `b`. -/
theorem divEstimateDigits_eq_div (B u v w y1 y0 K T s M Y N b : ℕ)
    (hM : M = u * B ^ 2 + v * B + w) (hY : Y = y1 * B + y0)
    (hN : N = M * K + T) (hb : b = Y * K + s) (hK : 1 ≤ K) (hT : T < K) (hs : s < K) :
    divEstimateDigits B u v w y1 y0 = (N / K) / (b / K) :=
  sorry

/-- Source-literal reading of `Ch3.divEstimateDigits` through the canonical base-`B` digit vectors:
with base `B`, digit length `ℓ > 1`, running block `N` and divisor `b`, the estimate computed from
the three high block digits `r_{i+ℓ}, r_{i+ℓ-1}, r_{i+ℓ-2}` and the two high divisor digits
`b_{ℓ-1}, b_{ℓ-2}` is `divEstimateDigits` applied to those digit reads, i.e.
`(r_{i+ℓ} B^2 + r_{i+ℓ-1} B + r_{i+ℓ-2}) / (b_{ℓ-1} B + b_{ℓ-2})` on the digits of `N` and
`b`.
The digits are read as positions `ℓ`, `ℓ - 1`, `ℓ - 2` of the canonical little-endian digit
vector `Int.baseBDigits B _`. -/
theorem divEstimateDigits_digits (B : ℕ) (hB : 1 < B) (N b ℓ i : ℕ) (hℓ : 1 < ℓ) :
    divEstimateDigits B
        (Int.baseBDigit B (N : ℤ) (i + ℓ)) (Int.baseBDigit B (N : ℤ) (i + ℓ - 1))
        (Int.baseBDigit B (N : ℤ) (i + ℓ - 2)) (Int.baseBDigit B (b : ℤ) (ℓ - 1))
        (Int.baseBDigit B (b : ℤ) (ℓ - 2)) =
      ((Int.baseBDigit B (N : ℤ) (i + ℓ) * B ^ 2 +
            Int.baseBDigit B (N : ℤ) (i + ℓ - 1) * B +
            Int.baseBDigit B (N : ℤ) (i + ℓ - 2)) /
        (Int.baseBDigit B (b : ℤ) (ℓ - 1) * B + Int.baseBDigit B (b : ℤ) (ℓ - 2))) :=
  sorry

end Ch3

end
