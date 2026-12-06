/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-!
# Assumption 3.7.1: the standing normalization hypothesis of the Division with Remainder Algorithm

This module is the source-facing owner for source Assumption 3.7.1, the standing modelling
hypothesis
of §3.3.4 "Division with remainder". Based on the quotient-digit estimate of Theorem 3.2, the
source
presents "an algorithm for division with remainder that works if we assume that `b` is appropriately
'normalized,' meaning that `b_{ℓ-1} ≥ 2 ^ (w - 1)`, where `B = 2 ^ w`" (Fig. 3.1). The
hypothesis
is a
modelling convention imposed on the divisor, exactly like `Ch3.IsPowerOfTwoBase` (Remark 3.4.1) and
the standing hypotheses of Assumption 3.3.2, so it is a caller-supplied `Prop`, not a theorem.

The formal owner is the predicate `Ch3.IsNormalizedDivisor w b`, stating that the high-order
base-`B`
digit `b_{ℓ-1}` of the divisor `b` is at least `2 ^ (w - 1)`, where `B = 2 ^ w` and `ℓ` is the
divisor's
digit count. Its building blocks are the canonical digit owners of
`Ch3/Remark_3_7_9_Representation.lean`:
the digit read `b_{ℓ-1}` is
`Int.baseBDigit (2 ^ w) b (Int.baseBDigitCount (2 ^ w) b - 1)`, so `ℓ`
is
`Int.baseBDigitCount (2 ^ w) b` and no new digit read is introduced.
-/

public section

namespace Ch3

/-- Assumption 3.7.1 (1): `b` is "appropriately normalized" as a divisor for the
Division with Remainder Algorithm of Fig. 3.1 at word size `w`, meaning that its high-order
base-`B` digit satisfies
`b_{ℓ-1} ≥ 2 ^ (w - 1)`, where `B = 2 ^ w` and `ℓ` is the divisor's digit count. Written
with the
canonical digit read of `Ch3/Remark_3_7_9_Representation.lean`, this is
`2 ^ (w - 1) ≤ Int.baseBDigit (2 ^ w) b (Int.baseBDigitCount (2 ^ w) b - 1)`. -/
def IsNormalizedDivisor (w : ℕ) (b : ℤ) : Prop :=
  2 ^ (w - 1) ≤ Int.baseBDigit (2 ^ w) b (Int.baseBDigitCount (2 ^ w) b - 1)

/-- Assumption 3.7.1 (2): `b` is appropriately normalized for the Division with Remainder
Algorithm of Fig. 3.1 at word size `w` exactly when its high-order base-`B` digit `b_{ℓ-1}` is at
least `2 ^ (w - 1)`,
where `B = 2 ^ w` and `ℓ` is the divisor's digit count. This is the source-faithful reading of the
assumption's condition `b_{ℓ-1} ≥ 2 ^ (w - 1)`. -/
theorem isNormalizedDivisor_iff (w : ℕ) (b : ℤ) :
    IsNormalizedDivisor w b ↔
      2 ^ (w - 1) ≤ Int.baseBDigit (2 ^ w) b (Int.baseBDigitCount (2 ^ w) b - 1) :=
  sorry

/-- Defining unfolding of `Ch3.IsNormalizedDivisor`: the predicate is the inequality
`2 ^ (w - 1) ≤ Int.baseBDigit (2 ^ w) b (Int.baseBDigitCount (2 ^ w) b - 1)`. -/
theorem isNormalizedDivisor_def (w : ℕ) (b : ℤ) :
    IsNormalizedDivisor w b =
      (2 ^ (w - 1) ≤ Int.baseBDigit (2 ^ w) b (Int.baseBDigitCount (2 ^ w) b - 1)) :=
  sorry

/-- Assumption 3.7.1 (3), with the divisor's digit count `ℓ` named explicitly: given
`ℓ = Int.baseBDigitCount (2 ^ w) b`, the divisor `b` is normalized exactly when its top digit read
at
position `ℓ - 1` is at least `2 ^ (w - 1)`, i.e. `b_{ℓ-1} ≥ 2 ^ (w - 1)` with `B = 2 ^ w`.
This
makes
the source's notation `b_{ℓ-1}` literal for a caller that has already fixed `ℓ`. -/
theorem isNormalizedDivisor_iff_digitCount (w ℓ : ℕ) (b : ℤ)
    (hℓ : Int.baseBDigitCount (2 ^ w) b = ℓ) :
    IsNormalizedDivisor w b ↔ 2 ^ (w - 1) ≤ Int.baseBDigit (2 ^ w) b (ℓ - 1) :=
  sorry

/-- Companion digit-range fact for Assumption 3.7.1: the high-order base-`B` digit `b_{ℓ-1}` of
the
divisor is below the base, `b_{ℓ-1} < 2 ^ w`, so a normalized divisor's top digit lies in the
interval
`2 ^ (w - 1) ≤ b_{ℓ-1} < 2 ^ w`. This pairs the normalization lower bound with the canonical
upper
bound on base-`B` digits. -/
theorem baseBDigit_highDigit_lt_basePow (w : ℕ) (b : ℤ) (hw : 1 ≤ w) :
    Int.baseBDigit (2 ^ w) b (Int.baseBDigitCount (2 ^ w) b - 1) < 2 ^ w :=
  sorry

-- Assumption 3.7.1: canonical digit owners of §3.3.5 the normalization hypothesis is built on,
-- together with the new owner and its companions.
#check Int.baseBDigit
#check Int.baseBDigitCount
#check Int.baseBDigits_lt_base
#check Ch3.IsNormalizedDivisor
#check Ch3.isNormalizedDivisor_iff
#check Ch3.isNormalizedDivisor_iff_digitCount

end Ch3
