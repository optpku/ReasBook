/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.FermatPsp
public import Mathlib.FieldTheory.Finite.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_1

/-!
# Remark 8.13.1: the Fermat primality test can falsely report a composite as prime

The source opens §8.9 (Probabilistic algorithms) by recalling the trial-and-error primality test
seen at the end of §3.4 — the Fermat test — and noting that it *might incorrectly assert that a
composite number is prime*; the next chapter repairs this with a small modification whose failure
probability is extremely small.

The remark introduces no new object of its own. Its mathematical content is the false-positive
phenomenon of the Fermat test, which mathlib already owns:

- "`n` passes the Fermat primality test to base `b`" is `Nat.ProbablePrime n b`, i.e.
  `n ∣ b ^ (n - 1) - 1`.
- "a composite number is (incorrectly) declared prime" is `Nat.FermatPsp n b`, i.e. `n` is a
  probable prime to base `b` with `1 < n` and `n` not prime.
- That the test really can be fooled is certified by `Nat.exists_infinite_pseudoprimes` and
  `Nat.infinite_setOf_pseudoprimes`: for every base `b ≥ 1` there are infinitely many such `n`.
- The true-prime case of the test is Fermat's little theorem, `ZMod.pow_card_sub_one_eq_one`.
- The "next chapter … extremely small" promise is the repository datum `Ch10.probCompositeRPBit`,
  the ℓ-bit Miller–Rabin failure probability `γ′(ℓ, k)`.

The canonical owners are recorded in the reuse block below rather than restated as local aliases.
-/

@[expose] public section

-- Remark 8.13.1 canonical reuse: the Fermat test's "passes to base b" is `Nat.ProbablePrime`, its
-- false-positive failure "composite declared prime" is `Nat.FermatPsp`, and the certified existence
-- of infinitely many such failures is `Nat.exists_infinite_pseudoprimes` /
-- `Nat.infinite_setOf_pseudoprimes`. The true-prime case is Fermat's little theorem
-- `ZMod.pow_card_sub_one_eq_one`. The forward reference "in the next chapter … the probability of
-- making such a mistake is extremely small" is the repository owner `Ch10.probCompositeRPBit`.
#check @Nat.ProbablePrime
#check @Nat.FermatPsp
#check @Nat.exists_infinite_pseudoprimes
#check @Nat.infinite_setOf_pseudoprimes
#check @Nat.probablePrime_iff_modEq
#check @Nat.fermatPsp_base_one
#check @ZMod.pow_card_sub_one_eq_one
#check @ANT.Ch10.mr_one_sided_error

/-- Remark 8.13.1: the Fermat primality test of §3.4 has false positives — for every base `b ≥ 1`
there are arbitrarily large composite `n` that the test declares to be prime, i.e. composite
`n` with `Nat.ProbablePrime n b`. This is the remark's sole mathematical content, phrased through
the mathlib predicate `Nat.FermatPsp` (`ProbablePrime n b ∧ ¬n.Prime ∧ 1 < n`); the arithmetic of
the test lives in `Nat.probablePrime_iff_modEq`, and the next-chapter failure probability it
advertises is `Ch10.probCompositeRPBit`. -/
theorem fermatTest_false_positive {b m : ℕ} (hb : 1 ≤ b) :
    ∃ n : ℕ, Nat.FermatPsp n b ∧ m ≤ n := sorry
