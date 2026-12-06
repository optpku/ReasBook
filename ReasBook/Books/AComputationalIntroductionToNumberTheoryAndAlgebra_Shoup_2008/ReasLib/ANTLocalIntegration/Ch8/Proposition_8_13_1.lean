/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.FermatPsp
public import Mathlib.NumberTheory.SumTwoSquares
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_13_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_15_ProbCompositeRPBit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Assumption_9_5_1_ProbabilisticPrimality

/-!
# Proposition 8.13.1: motivating probabilistic algorithms

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 295.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 295.







The paragraph introduces no new object; it recalls two already-owned phenomena and states the §9
conventions. Its two substantive mathematical clauses are formalized atomically below, each through
its canonical owner:

- Clause (1), the §3.4 Fermat primality test, is the assertion that the test can misreport a
  composite number as prime. The predicate "`n` is a (composite) probable prime to base `b`" is
  `Nat.FermatPsp`, and the certified existence of arbitrarily large such `n` is
  `Nat.exists_infinite_pseudoprimes`.
- Clause (2), the §4.5 randomized procedure for Fermat's two squares theorem, yields the
  constructive existence statement `∃ a b, a ^ 2 + b ^ 2 = p` for a prime
  `p ≠ 3 (mod 4)`, matching `Nat.Prime.sq_add_sq`.

The remaining prose — the "in the next chapter … extremely small" promise and the "only
random-bit algorithms / pseudo-random bit generator" convention — carries no theorem
content and is recorded in the canonical reuse block against its owners. No
`RandomBitAlgorithm` package is introduced: that
vocabulary already has owners in §9 (`ProbabilisticPrimalityTest`,
`ProbabilisticAlgorithm.Algorithm`), and inventing a new empty scaffold here would duplicate them.
-/

@[expose] public section

/-- Proposition 8.13.1 (1): the §3.4 probabilistic primality test can erroneously report a
composite as prime — for every base `b ≥ 1` there are arbitrarily large composite `n` that the
test accepts, i.e. composite `n` satisfying `Nat.ProbablePrime n b`, packaged as `Nat.FermatPsp n b`
(`Nat.ProbablePrime n b ∧ ¬n.Prime ∧ 1 < n`). This restates the reused owner
`Ch8.fermatTest_false_positive` under the §9 probabilistic-algorithm framing; the "next chapter …
extremely small" failure probability it advertises is `Ch10.probCompositeRPBit`. -/
theorem fermatTest_false_positive_at_any_base {b m : ℕ} (hb : 1 ≤ b) :
    ∃ n : ℕ, Nat.FermatPsp n b ∧ m ≤ n := sorry

/-- Proposition 8.13.1 (2): the §4.5 randomized procedure makes Fermat's two squares theorem
constructive — for a prime `p` with `p % 4 ≠ 3` there are `a b : ℕ` with
`a ^ 2 + b ^ 2 = p`. This is the existence clause matching the canonical owner
`Nat.Prime.sq_add_sq`; the source's point is that
randomization yields an always-correct output (only the running time is merely bounded in
expectation), so no output-correctness law beyond existence is asserted here. -/
theorem twoSquares_constructive_exists {p : ℕ} (hp : p.Prime) (h4 : p % 4 ≠ 3) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := sorry

-- Proposition 8.13.1 canonical reuse. Clause (1): the Fermat test's "passes to base `b`" is
-- `Nat.ProbablePrime`, its false-positive "composite declared prime" is `Nat.FermatPsp`, and the
-- certified existence of arbitrarily large such failures is `Nat.exists_infinite_pseudoprimes`
-- (restated by the project owner `Ch8.fermatTest_false_positive`). Clause (2): the two-squares
-- constructivity is `Nat.Prime.sq_add_sq`, with the square root of `-1` modulo `p` supplied by
-- `ZMod.exists_sq_eq_neg_one_iff`. The forward reference "in the next chapter … the
-- probability of making such a mistake is extremely small" is the repository owner
-- `Ch10.probCompositeRPBit`, and
-- the §9 "random-bit algorithm with one-sided error" convention is owned by
-- `Ch9.ProbabilisticPrimalityTest`.
#check @Nat.ProbablePrime
#check @Nat.FermatPsp
#check @Nat.exists_infinite_pseudoprimes
#check @fermatTest_false_positive
#check @Nat.Prime.sq_add_sq
#check @ZMod.exists_sq_eq_neg_one_iff
#check @Ch10.probCompositeRPBit
#check @ProbabilisticPrimalityTest
