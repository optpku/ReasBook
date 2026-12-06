/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_3_DigitSearchCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Proposition_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exercise 3.7.3: the naive exhaustive search for `qᵢ = ⌊r / (B ^ i * b)⌋` costs `O (ℓ)`

Source §3.3.4 "Division with remainder", the prose paragraph preceding Theorem 3.1. After fixing
the running-block quotient digit `qᵢ = ⌊r / (B ^ i * b)⌋`, the source remarks that one "could in
theory just try all possible choices for `qᵢ`", which "would take time `O (B · ℓ)`, and viewing `B`
as a constant, this is `O (ℓ)`".

The object `⌊r / (B ^ i * b)⌋` is the existing chapter owner `Ch3.divRemQuotient` and is not
redeclared; the labeled bridge `Ch3.exercise_3_7_3_digit_eq_divRemQuotient` ties the source's
`⌊r / (B ^ i * b)⌋` to it. The exhaustive-search work is the concrete cost model
`Ch3.digitSearchStepCount B ℓ = B * ℓ` (owned by `Ch3/Exercise_3_7_3_DigitSearchCost.lean`), and the
two `O`-estimates are stated as mathlib `Asymptotics.IsBigO` at fixed base `B`, matching the
chapter's `Ch3/Remark_3_7_2_MulCost` convention: with the number `ℓ` of divisor positions held
constant the cost is `O (B · ℓ)`, and with the base `B` fixed the cost is `O (ℓ)`. The second
argument of `digitSearchStepCount` is that number of divisor positions, not an unrelated digit
length. Both sides are cast into `ℤ`
since mathlib's canonical `Asymptotics.IsBigO` over `ℤ` is the owner of the `O`-notation while `ℕ`
carries no norm instance. The qualitative "we can do much better" is the content of the later
Theorem 3.1/3.2 and is not asserted here.
-/

open Filter Asymptotics

namespace Ch3

public section

/-- Exercise 3.7.3: the paragraph's quotient digit `⌊r / (B ^ i * b)⌋` is the existing chapter
owner `Ch3.divRemQuotient B b i r`, the value `r / (B ^ i * b)`. -/
theorem exercise_3_7_3_digit_eq_divRemQuotient (B b i r : ℕ) :
    r / (B ^ i * b) = divRemQuotient B b i r :=
  sorry

/-- Exercise 3.7.3 (1): the `O (B · ℓ)` reading at fixed base `B`. Here `ℓ` is the number of
divisor positions scanned by the naive exhaustive search for the quotient digit
`⌊r / (B ^ i * b)⌋`, so the search costs `O (B · ℓ)`. The comparison function is `B * ℓ` away from
the single point `ℓ = 0`, where the step count `B * 0 = 0` vanishes. -/
theorem exercise_3_7_3_digitSearchAt_isBigO (B : ℕ) :
    (fun ℓ : ℕ ↦ ((digitSearchStepCount B ℓ : ℕ) : ℤ)) =O[atTop]
      (fun ℓ : ℕ ↦ if ℓ = 0 then (1 : ℤ) else ((B * ℓ : ℕ) : ℤ)) :=
  sorry

/-- Exercise 3.7.3 (1): non-vacuity complement of the preceding estimate. At a positive number `ℓ`
of divisor positions, the `O (B · ℓ)` bound compares the step count against the nonzero `B * ℓ`. -/
theorem exercise_3_7_3_digitSearchAt_ne_zero (B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    ((digitSearchStepCount B ℓ : ℕ) : ℤ) = ((B * ℓ : ℕ) : ℤ) :=
  sorry

/-- Exercise 3.7.3 (2): the source's "viewing `B` as a constant, this is `O (ℓ)`" reading, where
`ℓ` is the number of divisor positions. For a fixed base `B` with `1 ≤ B`, the naive exhaustive
search for the quotient digit `⌊r / (B ^ i * b)⌋` costs `O (ℓ)`; the comparison function is `ℓ`
away from the single vanishing point `ℓ = 0`. -/
theorem exercise_3_7_3_digitSearchConstantB_isBigO {B : ℕ} (hB : 1 ≤ B) :
    (fun ℓ : ℕ ↦ ((digitSearchStepCount B ℓ : ℕ) : ℤ)) =O[atTop]
      (fun ℓ : ℕ ↦ if ℓ = 0 then (1 : ℤ) else ((ℓ : ℕ) : ℤ)) :=
  sorry

/-- Enumerate every possible quotient digit and select the largest feasible product. -/
def trialQuotientDigit (B r b : ℕ) : ℕ :=
  ((Finset.range B).filter (fun q ↦ q * b ≤ r)).sup id

theorem trialQuotientDigit_spec (B r b : ℕ) (hB : 1 < B) (hb : 0 < b) (hr : r < B*b) :
    trialQuotientDigit B r b = r / b :=
  sorry

/-- Exhaustive digit testing uses at most B single-digit products and comparisons of ℓ-digit blocks. -/
theorem trialQuotientDigit_actual_RAM (B : ℕ) (hB : 1 < B) :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ rs bs : List ℕ, 0 < bs.length → rs.length ≤ bs.length + 1 →
        (∀ digit ∈ rs, digit < B) → (∀ digit ∈ bs, digit < B) → bs.getLastD 0 ≠ 0 →
        Nat.ofDigits B rs < B * Nat.ofDigits B bs →
        ANTLocal.IntRAM.ComputesRawWithin code (arithmeticDigitInput rs bs)
          [(trialQuotientDigit B (Nat.ofDigits B rs) (Nat.ofDigits B bs) : ℤ)]
          ((K : ℝ) * B * bs.length) C d :=
  sorry

end

end Ch3

-- Exercise 3.7.3: the paragraph's digit `⌊r / (B ^ i * b)⌋` is the existing chapter owner, together
-- with the loop invariant that makes it a base-`B` digit.
#check Ch3.divRemQuotient
#check Ch3.divRemQuotient_def
#check Ch3.divRemQuotient_lt_base
#check Ch3.DivRemLoopInvariant
#check Ch3.divRemLoopInvariant_iff

-- Exercise 3.7.3: the base-`B` digit vectors of the running block and the divisor.
#check Nat.digits
#check Nat.ofDigits

-- Exercise 3.7.3: the concrete naive-search cost data and the labeled bridge/estimates.
#check Ch3.digitSearchCandidates
#check Ch3.digitSearchStepCount
#check Ch3.digitSearchStepCount_eq
#check Ch3.digitSearchStepCount_eq_mul
#check Ch3.exercise_3_7_3_digit_eq_divRemQuotient
#check Ch3.exercise_3_7_3_digitSearchAt_isBigO
#check Ch3.exercise_3_7_3_digitSearchConstantB_isBigO
