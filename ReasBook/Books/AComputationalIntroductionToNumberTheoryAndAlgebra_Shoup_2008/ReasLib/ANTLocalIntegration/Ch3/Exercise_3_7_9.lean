/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_9_DivEstimate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Proposition_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-!
# Exercise 3.7.9: the unnormalized three-digit quotient-digit estimate overshoots by at most one

Source §3.3.4 Division with remainder, **Exercise 3.7.9** (printed in the source as "EXERCISE
3.19"). Run the division-with-remainder algorithm of Fig. 3.1 for digit length `ℓ > 1` *without*
normalizing `b`, but instead compute the line-4 value

`qᵢ ← ⌊(r_{i+ℓ} B^2 + r_{i+ℓ-1} B + r_{i+ℓ-2}) / (b_{ℓ-1} B + b_{ℓ-2})⌋`.

The source asks: *"Show that `qᵢ` is either equal to the correct quotient digit, or the correct
quotient digit plus 1."* The source adds that "the numbers involved in the computation are larger
than `B^2`".

The line-4 estimate is the reusable owner `Ch3.divEstimateDigits` (in
`Ch3/Exercise_3_7_9_DivEstimate`). Writing the running block as `N = (u B^2 + v B + w) K + T` with
high block digits `u, v, w` and low tail `T < K`, and the current divisor as `b = (y1 B + y0) K + s`
with high divisor digits `y1, y0` and low tail `s < K`, the *correct quotient digit* is the block
quotient `⌊r / B^i⌋ / ⌊b / B^{ℓ-2}⌋`, i.e. `N / b` in the packed coordinates. The assertion
is that `Ch3.divEstimateDigits B u v w y1 y0` is `N / b` or `N / b + 1`.

The running-block invariant of the algorithm (§3.3.4 Prop 3.7.1, `Ch3.DivRemLoopInvariant`:
`0 ≤ r < B^(i+1) b`) is what makes the true digit a valid base-`B` digit. It is exposed below as
the explicit hypothesis `N < B * b`; the companion `exercise_3_7_9_digitInvariant_iff` identifies
it with the digit-validity condition `N / b ≤ B - 1`.
-/

public section

-- Exercise 3.7.9: the line-4 estimate against the algorithm's own digit machinery. The estimate is
-- the new owner `Ch3.divEstimateDigits`; the normalized comparison is the chapter's
-- `Ch3.divRemQuotient` and its running-block invariant `Ch3.DivRemLoopInvariant`.
#check Ch3.divEstimateDigits
#check Ch3.divEstimateDigits_eq_div
#check Ch3.divEstimateDigits_digits
#check Ch3.divRemQuotient
#check Ch3.DivRemLoopInvariant
#check Int.baseBDigit
#check Nat.div_lt_iff_lt_mul
#check Nat.le_div_iff_mul_le
#check Nat.div_add_mod
#check Nat.mod_lt

namespace Ch3

/-- Helper (not a labeled clause): the running-block invariant of the Fig. 3.1 algorithm,
`N < B * b`, is exactly the condition that the true quotient digit `N / b` is a valid base-`B`
digit, `N / b ≤ B - 1`. This connects the explicit hypothesis of `exercise_3_7_9` to the §3.3.4
digit-validity language of `Ch3.DivRemLoopInvariant`, whose conclusion `qᵢ < B` is the normalized
analogue. -/
theorem exercise_3_7_9_digitInvariant_iff (B N b : ℕ) (hB : 1 < B) (hb : b ≠ 0) :
    N < B * b ↔ N / b ≤ B - 1 :=
  sorry

/-- Exercise 3.7.9: run the Fig. 3.1 division-with-remainder algorithm for digit length `ℓ > 1`
*without* normalizing `b`, estimating the line-4 quotient digit as
`qᵢ ← ⌊(r_{i+ℓ} B^2 + r_{i+ℓ-1} B + r_{i+ℓ-2}) / (b_{ℓ-1} B + b_{ℓ-2})⌋`. Then `qᵢ` is
either the correct quotient digit `⌊r / B^i⌋ / ⌊b / B^{ℓ-2}⌋` or that digit plus one.

In packed coordinates the running block is `N = (u * B^2 + v * B + w) * K + T` and the divisor is
`b = (y1 * B + y0) * K + s`, where `u, v, w` are the three high block digits (`u < B`, `v < B`,
`w < B`), `y1, y0` the two high divisor digits (`y1 ≠ 0`, `y0 < B`), `K = B^{ℓ-2} ≥ 1` the
digit shift, and `T < K`, `s < K` the low tails; the source's `qᵢ` is
`Ch3.divEstimateDigits B u v w y1 y0` and the correct digit is `N / b`. Under the running-block
invariant `N < B * b` of §3.3.4, the estimate is `N / b` or `N / b + 1`. -/
theorem exercise_3_7_9
    (B u v w y1 y0 K T s : ℕ) (hB : 1 < B)
    (hu : u < B) (hv : v < B) (hw : w < B) (hy1 : y1 ≠ 0) (hy0 : y0 < B)
    (hK : 1 ≤ K) (hT : T < K) (hs : s < K)
    (h : (u * B ^ 2 + v * B + w) * K + T < B * ((y1 * B + y0) * K + s)) :
    divEstimateDigits B u v w y1 y0 =
        ((u * B ^ 2 + v * B + w) * K + T) / ((y1 * B + y0) * K + s) ∨
      divEstimateDigits B u v w y1 y0 =
        ((u * B ^ 2 + v * B + w) * K + T) / ((y1 * B + y0) * K + s) + 1 :=
  sorry

end Ch3

end
