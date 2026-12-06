/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_1_ResidueClass
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Remark 5.8.2: necessary and sufficient conditions for primes in an arithmetic progression

Source (Shoup, §5.5.4, "Primes in arithmetic progressions", preamble to Theorem 5.20): after
recalling that the arithmetic progression with first term `a` and common difference `d` consists
of the integers `a + d * m`, `m = 0, 1, 2, …`, the remark asks under what conditions such a
progression contains infinitely many primes, equivalently under what conditions there are
infinitely many primes `p ≡ a (mod d)`. It then records the two halves of the answer.

This item introduces no new mathematical owner. The progression carrier is the existing set
`Int.arithmeticProgression a d` of `Ch5.Definition_5_8_1`. The necessary-condition leg is an
elementary fact about the terms of that set (mathlib packages no such fact) and is stated below as
the labelled entries `(1)`. The sufficient-condition leg is Dirichlet's theorem, whose canonical
owner is `Nat.infinite_setOf_prime_and_modEq` in `Mathlib.NumberTheory.LSeries.PrimesInAP`; because
its content is exactly the chapter's Theorem 5.8.1 (`Ch5.Theorem_5_8_1`), it is recorded by
a labelled `#check` block, `(2)`, rather than re-owned here.
-/

namespace Int

@[expose] public section

/-- Remark 5.8.2 (1), the necessary condition (Shoup §5.5.4). If `a` and `d` have a common factor
`c > 1`, then every term `a + d * m` of the progression `Int.arithmeticProgression a d` is divisible
by `c`, and consequently the progression contains at most one prime. The common divisor `c` and its
divisibility of `a` and `d` are kept explicit, mirroring the source's "common factor `c > 1`": from
`1 < c`, `c ∣ a.natAbs`, and `c ∣ d` the conclusion is the per-term divisibility
`(c : ℤ) ∣ a + d * ↑m`. Because `c > 1` and any divisor of a term that is itself a term is
`±c`, at most one prime can lie in the progression. -/
theorem commonDivisor_dvd_arithmeticProgression {a : ℤ} {d m c : ℕ} (hc : 1 < c)
    (hca : c ∣ a.natAbs) (hcd : c ∣ d) : (c : ℤ) ∣ a + d * (m : ℤ) :=
  sorry

/-- Remark 5.8.2 (2), the necessary condition (Shoup §5.5.4), set form: for a common factor `c > 1`
of `a` and `d`, the progression `Int.arithmeticProgression a d` contains at most one prime. A
prime of the set is an integer `p` that is `Prime` and is a term `a + d * m` of the progression;
"at most one" is the assertion that this set of primes is a `Subsingleton`. -/
theorem commonDivisor_atMostOne_prime_arithmeticProgression {a : ℤ} {d : ℕ} {c : ℕ}
    (hc : 1 < c) (hca : c ∣ a.natAbs) (hcd : c ∣ d) :
    {p : ℤ | 0 < p ∧ Prime p ∧ p ∈ arithmeticProgression a d}.Subsingleton :=
  sorry

end

end Int

-- Remark 5.8.2 (3): the sufficient condition is Dirichlet's theorem (Shoup Theorem 5.20). Its
-- canonical owner is `Nat.infinite_setOf_prime_and_modEq`, with the "arbitrarily large" companion
-- `Nat.frequently_atTop_prime_and_modEq` and the integer-residue owner
-- `Nat.forall_exists_prime_gt_and_zmodEq` (the last matches the source's literal `a ∈ ℤ`).
-- This is the same content as the chapter's Theorem 5.8.1, recorded here as a labelled canonical
-- reuse rather than a new owner.
#check @Nat.infinite_setOf_prime_and_modEq
#check @Nat.frequently_atTop_prime_and_modEq
#check @Nat.forall_exists_prime_gt_and_modEq

-- Remark 5.8.2 (3), continued: the project's progression carrier, its defining membership, and
-- its residue-class bridge from `Definition 5.8.1`, which realize the remark's "equivalently,
-- infinitely many primes `p ≡ a (mod d)`".
#check @Int.arithmeticProgression
#check @Int.mem_arithmeticProgression
#check @Int.mem_arithmeticProgression_iff_modEq
