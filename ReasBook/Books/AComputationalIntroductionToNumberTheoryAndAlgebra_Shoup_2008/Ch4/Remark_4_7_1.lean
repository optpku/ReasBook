/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Exercise_1_3_15_ReducedFractions

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_7_1_Digits
public import Mathlib.Data.Rat.Defs

/-!
# Remark 4.7.1 (source §4.6.1): Bob's game of recovering `z = s / t` from high-order digits

Source passage (Shoup, §4.6.1, opening of "Application: recovering fractions from their decimal
expansions"):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 110.



See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 111.




The remark is a question with a two-sided answer, so it is recorded as two atomic clauses:
clause (1) is the "no" side (too few digits, so `z` is not determined) and clause (2) is the "yes"
side (enough digits, so `z` is determined).

## Formalization notes

The source's `k` high-order digits `z₁, …, z_k` of `z = s / t` are modeled by the integer
`digitsValue s t k`, the integer whose base-`10` representation is that digit string; for `s < t` it
coincides with the truncation `⌊10 ^ k * s / t⌋ = highDigits s t k` (the source's `⌊10 ^ e z⌋`,
equation (4.20)). "Agrees in its high-order `k` digits" is therefore `digitsValue` agreement, and
all of `highDigits`, `digits`, `digitsValue` are the concrete `Nat` owners imported from
`Ch4.Remark_4_7_1_Digits`; they are not redefined here.

Clause (2) states the source's threshold literally: if `10 ^ k > 2 * M ^ 2`, then agreement of the
truncations forces `s / t = s' / t'`. Clause (1) states the source's qualitative "no" side through
the faithful counting form of Exercise 1.33: the number of distinct values `s / t` with
`0 ≤ s < t ≤ M` is `Ω(M ^ 2)`, i.e. bounded below by a positive constant times `M ^ 2`; so there
are far more values than the `10 ^ k ≤ M ^ 2` possible digit strings when `10 ^ k` is much smaller
than `M ^ 2`.
It is deliberately *not* phrased as a per-`k` witness of two colliding fractions below the literal
threshold `10 ^ k ≤ M ^ 2`, which is false for individual `(M, k)` (e.g. `M = 4`, `k = 1`).

Both statements still await proof (`sorry`); the digit data they speak about is explicit.
-/

/-- All rational values in [0,1) with denominator at most M. -/
public def fractionValuesUpTo (M : ℕ) : Finset ℚ :=
  Nat.fareyFractions M

public theorem remark_4_7_1_many_fractions (M : ℕ) (hk : 1 ≤ M) :
    M ^ 2 / 4 ≤ (fractionValuesUpTo M).card :=
  sorry

/-- Remark 4.7.1 (2), the "yes" side of the game: if Alice gives Bob enough high-order digits —
`10 ^ k > 2 * M ^ 2` — then Bob can determine `z`. Any fraction `s' / t'` with `0 ≤ s' < t' ≤ M`
whose decimal expansion agrees with that of `s / t` in its first `k` digits `z₁, …, z_k` must equal
`s / t`. -/
public theorem remark_4_7_1_determined_by_enough_digits (M k s t s' t' : ℕ)
    (hk : 1 ≤ k) (hbig : 2 * M ^ 2 < 10 ^ k)
    (hlt : s < t) (hle : t ≤ M) (hlt' : s' < t') (hle' : t' ≤ M)
    (hagree : digitsValue s t k = digitsValue s' t' k) :
    (s : ℚ) / t = (s' : ℚ) / t' :=
  sorry
