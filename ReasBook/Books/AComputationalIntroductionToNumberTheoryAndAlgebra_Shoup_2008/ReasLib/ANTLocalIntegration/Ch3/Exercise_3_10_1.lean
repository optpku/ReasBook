/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Example_3_10_1_LenWidthDigitCost
public import Mathlib.Analysis.Asymptotics.Defs

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.GeneralizedDigitCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_2_MulCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_8_DivisionCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM

/-!
# Exercise 3.10.1: assembly language, the base `B`, and the quadratic factor of four

The source's §3.6 "Notes" passage on the practical implementation of large-integer arithmetic makes
two quantitative points, against the background of §3.3's roughly-pencil multiplication and
division algorithms.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 89. Lean references include `Machine.RAM`.









See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 89. Lean references include `GeneralizedDigitCount.baseDigitCost`.






The empirical commentary — the general efficiency of hand-crafted code, the GMP reference, and the
"five- to ten-fold decrease" — asserts no formula and is prose only.

The file records the ambient vocabulary of §§3.2–3.3 that the passage relies on, together with the
reusable base digit count, its quadratic cost, and the quantitative content of the passage, as a
labeled `#check` block over complete expected types.
-/

open Ch3

public section

/-- Exercise 3.10.1 (1): the source's "the effect of doubling the bit-length of `B` is to decrease
the running time of these algorithms by a factor of four", as the per-digit quadratic fact. At base
bit length `w` (`B = 2 ^ w`) the input has `n = GeneralizedDigitCount.baseDigitCount ℓ w` base-`B`
digits, and at base `2 * w` it has at most `(n + 1) / 2` digits; since the basic algorithms cost the
square of the digit count, the per-digit cost obeys `n ^ 2 ≤ 4 * ((n + 1) / 2) ^ 2`, the discrete
factor of four. -/
public theorem Exercise_3_10_1_doubling_base_quarters_cost (n : ℕ) :
    n ^ 2 ≤ 4 * ((n + 1) / 2) ^ 2 :=
  GeneralizedDigitCount.baseDigitCount_double_quarters_cost n

/-- Exercise 3.10.1 (2): the coarse non-increase view of "the effect of doubling the bit-length of
`B`" at the per-length cost layer. Doubling the base's bit length from `w` to `2 * w` does not
increase the quadratic cost `GeneralizedDigitCount.baseDigitCost` in the base-`B` digit count of an
`ℓ`-bit number. This records only the halving of the digit count (hence a non-increase of the cost),
not the quantitative factor of four of clause (1). -/
public theorem Exercise_3_10_1_quadratic_doubling_base (ℓ w : ℕ) (hw : 0 < w) :
    GeneralizedDigitCount.baseDigitCost (GeneralizedDigitCount.baseDigitCount ℓ (2 * w)) ≤
      GeneralizedDigitCount.baseDigitCost (GeneralizedDigitCount.baseDigitCount ℓ w) :=
  GeneralizedDigitCount.baseDigitCost_double_le ℓ w hw

/-- Exercise 3.10.1 (3): the assembly regime in which `B` may be taken "much closer, or even equal,
to the word-size of the machine", rather than the §3.3 about-half-word-size base. At an explicit
nondegenerate word bit length `w` (`0 < w`) with `w ≤ Nat.size ℓ`, the number of base-`B` digits
never exceeds the input's bit length, so each digit fits the input's word and a single base-`B`
operation is one machine instruction. -/
public theorem Exercise_3_10_1_base_at_word_size (ℓ w : ℕ) (hw : 0 < w) (h : w ≤ Nat.size ℓ) :
    GeneralizedDigitCount.baseDigitCount ℓ w ≤ Nat.size ℓ :=
  GeneralizedDigitCount.baseDigitCount_le ℓ w hw h

/-- Exercise 3.10.1 (4): the contrast with "we suggested in §3.3 using a value for the base `B` of
about half the word-size of the machine". For a word bit length `w` with `0 < w`, the about-half
base `B = 2 ^ (w / 2)` has at least as many base-`B` digits as the word-size base `B = 2 ^ w`. The
side condition `2 ≤ w` keeps the half-word base nondegenerate (`w / 2 > 0`), avoiding division by a
zero-width base; it is exactly the regime in which "about half the word-size" is a genuine base. -/
public theorem Exercise_3_10_1_half_word_base_digits (ℓ w : ℕ) (hw : 0 < w) (h2 : 2 ≤ w) :
    GeneralizedDigitCount.baseDigitCount ℓ w ≤ GeneralizedDigitCount.baseDigitCount ℓ (w / 2) :=
  GeneralizedDigitCount.baseDigitCount_half_le ℓ w hw h2

-- Exercise 3.10.1 (ambient anchors): the ambient vocabulary of §§3.2–3.3 the passage relies on.
-- The 32-bit/multiply-into-64-bit and divide-64-bit-by-32-bit instructions of the source are the
-- machine capabilities of the §3.2 idealized RAM `Machine.RAM` (unit-cost execution relation
-- `Machine.RAM.runsToIn` on integer memory cells); the §3.3 "basic algorithms for multiplication and
-- division" are the schoolbook digit-cost owners `Ch3.schoolbookMulStepCount` (`k · ℓ`) and
-- `Ch3.divisionDigitScale` (`ℓ · (k - ℓ + 1)`); the source's "number of base-`B` digits" and its
-- "quadratic" cost are the base digit count `GeneralizedDigitCount.baseDigitCount` and
-- `GeneralizedDigitCount.baseDigitCost`; and eventual behaviour is read through the chapter's big-O
-- surface `Asymptotics.IsBigO`.
#check (Machine.RAM : Type)
#check (Machine.RAM.runsToIn : Machine.RAM → (ℕ → ℤ) → ℕ → Prop)
#check (Ch3.schoolbookMulStepCount : ℕ → ℕ → ℕ)
#check (Ch3.divisionDigitScale : ℕ → ℕ → ℕ)
#check (Asymptotics.IsBigO : Filter ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop)

-- Exercise 3.10.1 (library content): the base-`B` digit count, its quadratic cost, and the
-- scaling, word-size and half-word-size facts recorded for the passage, checked with complete
-- expected types.
#check (GeneralizedDigitCount.baseDigitCount : ℕ → ℕ → ℕ)
#check (GeneralizedDigitCount.baseDigitCount_def :
  ∀ ℓ w : ℕ, GeneralizedDigitCount.baseDigitCount ℓ w = (Nat.size ℓ + (w - 1)) / w)
#check (GeneralizedDigitCount.baseDigitCount_le :
  ∀ ℓ w : ℕ, 0 < w → w ≤ Nat.size ℓ → GeneralizedDigitCount.baseDigitCount ℓ w ≤ Nat.size ℓ)
#check (GeneralizedDigitCount.baseDigitCount_le_of_le :
  ∀ ℓ w w' : ℕ, 0 < w → 0 < w' → w ≤ w' →
    GeneralizedDigitCount.baseDigitCount ℓ w' ≤ GeneralizedDigitCount.baseDigitCount ℓ w)
#check (GeneralizedDigitCount.baseDigitCount_eq_of_double :
  ∀ ℓ w : ℕ, 0 < w →
    GeneralizedDigitCount.baseDigitCount ℓ (2 * w) ≤ GeneralizedDigitCount.baseDigitCount ℓ w ∧
      GeneralizedDigitCount.baseDigitCount ℓ w ≤ 2 * GeneralizedDigitCount.baseDigitCount ℓ (2 * w))
#check (GeneralizedDigitCount.baseDigitCost : ℕ → ℕ)
#check (GeneralizedDigitCount.baseDigitCost_def :
  ∀ n : ℕ, GeneralizedDigitCount.baseDigitCost n = n ^ 2)
#check (GeneralizedDigitCount.baseDigitCount_double_quarters_cost :
  ∀ n : ℕ, n ^ 2 ≤ 4 * ((n + 1) / 2) ^ 2)
#check (GeneralizedDigitCount.baseDigitCost_double_le :
  ∀ ℓ w : ℕ, 0 < w →
    GeneralizedDigitCount.baseDigitCost (GeneralizedDigitCount.baseDigitCount ℓ (2 * w)) ≤
      GeneralizedDigitCount.baseDigitCost (GeneralizedDigitCount.baseDigitCount ℓ w))
#check (GeneralizedDigitCount.baseDigitCount_le_size :
  ∀ ℓ : ℕ, 0 < Nat.size ℓ →
    GeneralizedDigitCount.baseDigitCount ℓ (Nat.size ℓ) ≤ Nat.size ℓ)
#check (GeneralizedDigitCount.baseDigitCount_half_le :
  ∀ ℓ w : ℕ, 0 < w → 2 ≤ w →
    GeneralizedDigitCount.baseDigitCount ℓ w ≤ GeneralizedDigitCount.baseDigitCount ℓ (w / 2))


/-- At fixed positive width, ceiling rounding vanishes in the ratio of
quadratic digit costs. -/
theorem doubled_digit_width_quadratic_ratio (w : ℕ) (hw : 0 < w) :
    Filter.Tendsto
      (fun ℓ : ℕ ↦ (Ch3.lenWidthDigitCost ℓ (2 * w) : ℝ) / Ch3.lenWidthDigitCost ℓ w)
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  sorry

end
