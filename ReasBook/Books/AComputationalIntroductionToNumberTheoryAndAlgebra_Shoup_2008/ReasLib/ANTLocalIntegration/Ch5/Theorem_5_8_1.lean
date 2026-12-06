/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Remark_5_8_2

/-!
# Theorem 5.8.1 (Shoup Theorem 5.20): Dirichlet's theorem on primes in arithmetic progressions

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"), Theorem 5.20 (Dirichlet's theorem): for `a, d ∈ ℤ` with `d > 0` and
`gcd(a, d) = 1`, there are infinitely many primes `p ≡ a (mod d)`.

The source phrases this over `a, d ∈ ℤ` with the congruence `p ≡ a (mod d)` taken on integers, and
this file states exactly that shape. Mathlib's canonical owner of the same mathematics is
`Nat.infinite_setOf_prime_and_modEq` ("infinitely many primes `p ≡ a [MOD q]`" for `q ≠ 0` and
`a.Coprime q`); the chapter's progression carrier `Int.arithmeticProgression a d` and its
residue-class bridge `Int.mem_arithmeticProgression_iff_modEq` identify the progression reading with
the congruence reading, and the progression-form statement is recorded by
`Int.infinite_primes_arithmeticProgressionInt`. The canonical names are recorded below by `#check`
so downstream §5.5.4 work can use them directly.
-/

namespace Int

@[expose] public section

/-- Theorem 5.8.1 / Theorem 5.20 (Dirichlet's theorem, Shoup §5.5.4). For `a, d ∈ ℤ` with `d > 0`
and `gcd(a, d) = 1`, there are infinitely many primes `p ≡ a (mod d)`: the set of primes `p` that
are congruent to `a` modulo `d` is infinite. The hypotheses and objects are those of the source —
`d > 0` is `hd : 0 < d`, and `gcd(a, d) = 1` is `IsCoprime a (d : ℤ)` — and the conclusion is the
source's "infinitely many primes `p ≡ a [ZMOD d]`", taken over `ℤ` throughout. This is the
progression-form statement `Int.infinite_primes_arithmeticProgressionInt` read through the
residue-class bridge `Int.mem_arithmeticProgression_iff_modEq`. -/
theorem infinite_primes_modEq {a : ℤ} {d : ℕ} (hd : 0 < d) (ha : IsCoprime a (d : ℤ)) :
    {p : ℤ | 0 < p ∧ Prime p ∧ p ≡ a [ZMOD d]}.Infinite :=
  sorry

end

end Int

namespace Nat

-- Theorem 5.8.1 / Theorem 5.20: the canonical mathlib owner of "infinitely many primes
-- `p ≡ a (mod q)`", its "arbitrarily large" (`∃ᶠ … in atTop`) companion, and the integer-residue
-- (`a : ℤ`, `p ≡ a [ZMOD q]`) owner matching the source's literal `a ∈ ℤ`.
#check @infinite_setOf_prime_and_modEq
#check @frequently_atTop_prime_and_modEq
#check @forall_exists_prime_gt_and_zmodEq

end Nat
