/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.BinomialBounds

/-!
# Lemma 5.1.1 (book: Lemma 5.2): two elementary bounds on binomial coefficients

Source (Shoup, §5.1, Lemma 5.2): if `m` is a positive integer, then
`(2m choose m) ≥ 2^{2m} / (2m)` and `(2m+1 choose m) < 2^{2m}`.

The book's `(2m choose m)` is mathlib's `Nat.centralBinom m = (2 * m).choose m`, and the source's
`/` in the first inequality is honest division, so that clause is stated over `ℚ`. Both bounds are
reusable and live in `ReasLib/NumberTheory/BinomialBounds.lean`; this file is a thin source-facing
bridge that checks them at their complete types. The two displayed inequalities are independent, so
they correspond to two atomic declarations with contiguous label suffixes.
-/

/-
Lemma 5.1.1 (1): for a positive integer `m`, the central binomial coefficient `(2m choose m)` is at
least `2^{2m} / (2m)`; the quotient is taken over `ℚ` because the source's `/` is honest division.
-/
#check (Nat.centralBinom_ge_two_pow_div : (m : ℕ) → 0 < m → (2 : ℚ) ^ (2 * m) / (2 * m) ≤ (Nat.centralBinom m : ℚ))

/-
Lemma 5.1.1 (2): for a positive integer `m`, the odd-row binomial coefficient `(2m+1 choose m)` is
strictly less than `2^{2m}`.
-/
#check (Nat.choose_two_mul_add_one_lt_two_pow : (m : ℕ) → 0 < m → (2 * m + 1).choose m < 2 ^ (2 * m))
