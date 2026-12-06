/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_2_1_Pi
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_1_Chebyshev
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Remark_5_2_1_PrimeBitLength
public import Mathlib.NumberTheory.Bertrand

/-!
# Remark 5.2.1: Chebyshev's theorem says nothing about primes in `(m, 2m)`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 126.







The concrete interval object `Nat.primesBetween m` (the primes `p` with `m < p ≤ 2 * m`) is owned
together with its count `Nat.primeCountBetween` and the real-valued lift `Nat.primeCountBetweenReal`
by the foundation module `Ch5.Definition_5_2_1_Pi`; the bit-length finset `Nat.primesBE k` (the
primes of binary length `k`) is owned by `Ch5.Remark_5_2_1_PrimeBitLength`. The declarations below
are the source-facing readings of the remark: the interval count as a `Nat.primeCounting`
difference, the same count through the chapter's real-indexed `π` of `Ch5.Notation_5_1_1`, the
bridge from `Nat.primesBetween m` to the bit length of the primes it contains, a named bridge to the
`Θ` owner of Chebyshev's theorem, and the Bertrand contrast — the additional input that, unlike
Chebyshev's order statement, *does* settle the existence question.
-/

@[expose] public section

open scoped Nat.Prime Asymptotics

open Filter

namespace Nat

/-- Remark 5.2.1 (1): the number of primes between `m` and `2 * m` is the difference
`π (2 * m) - π m` of the canonical prime count; this is the source's "how many primes there are
between `m` and `2m`" read through `Nat.primeCounting`. -/
theorem primesBetween_card_eq_primeCounting (m : ℕ) :
    (primesBetween m).card = π (2 * m) - π m :=
  sorry

/-- Remark 5.2.1 (2), real-indexed reading: the number of primes between `m` and `2 * m` is the
difference `π(2 * m) - π(m)` of the chapter's real-indexed prime counter `Nat.primeCountingReal`
of Notation 5.1.1, the `π` notation used by Chebyshev's theorem and the later §5.2 results. -/
theorem primeCountingReal_interval (m : ℕ) :
    (primesBetween m).card = primeCountingReal (2 * m) - primeCountingReal m :=
  sorry

/-- Remark 5.2.1 (3), the "given bit length" reading: every prime `p` in the interval `(m, 2 * m]`
is a prime of bit length `Nat.log2 p`, i.e. it belongs to the concrete bit-length window
`Nat.primesBE (Nat.log2 p)` of `Ch5.Remark_5_2_1_PrimeBitLength`. Since `m < p` forces `p ≠ 0`,
this is the two-sided `Nat.log2_eq_iff` characterisation applied to the prime `p` itself; no
chapter-local bit-length predicate is introduced. -/
theorem mem_primesBE_log2 {p m : ℕ} (hp : p ∈ primesBetween m) :
    p ∈ primesBE (Nat.log2 p) :=
  sorry

/-- Remark 5.2.1 (4), the source's "given bit length" question made quantitative: for every `k ≥ 1`
the bit-length window `Nat.primesBE k` contains at least one prime, so the source's count of "primes
of a given bit length" is positive. This is mathlib's `Nat.exists_prime_lt_and_le_two_mul`
(Bertrand's postulate) applied at the level `2 ^ k`. -/
theorem primesBE_nonempty_bridge {k : ℕ} (hk : 0 < k) : (primesBE k).Nonempty :=
  primesBE_nonempty hk

/-- Remark 5.2.1 (5), the bridge to Chebyshev's theorem: the chapter's real-indexed `π` does have
the `Θ` order `π(x) = Θ(x / log x)` of Theorem 5.1.1. This records, verbatim at the chapter's own
`Θ` owner `Ch5.Theorem_5_1_1_Chebyshev.primeCountingReal_isTheta_div_log`, the *only* input the
remark says Chebyshev's theorem supplies about `π` — an order statement about the cumulative count,
which by itself yields no prime in the interval `(m, 2 * m]` nor any density estimate for that
interval. The remark's negative content is exactly this insufficiency, contrasted with clause (6). -/
theorem primeCountingReal_isTheta_div_log_own :
    Asymptotics.IsTheta atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ))
      (fun x : ℝ ↦ x / Real.log x) :=
  primeCountingReal_isTheta_div_log

/-- Remark 5.2.1 (6) (contrast with Bertrand's postulate, Theorem 5.8): the interval `(m, 2 * m)`
contains at least one prime for every positive integer `m`, so `(primesBetween m).card` is positive.
This is the fact supplied by Bertrand's postulate (`Nat.bertrand`), *not* by Chebyshev's theorem,
and is recorded here as the counterpart of the remark's insufficiency statement. -/
theorem primesBetween_card_pos (m : ℕ) (hm : 0 < m) : 0 < (primesBetween m).card :=
  sorry

end Nat

-- Remark 5.2.1: the canonical owners the remark contrasts. `Nat.primesBetween` /
-- `Nat.primeCountBetween` own the source's "primes between `m` and `2m`" and its count, the
-- real-indexed `Nat.primeCountingReal` is the `π` of Chebyshev's theorem, `Nat.primesBE` owns the
-- "primes of a given bit length", and `Asymptotics.IsTheta` is the chapter's `Θ` owner.
#check Nat.primesBetween
#check Nat.primeCountBetween
#check Nat.primeCountingReal
#check Nat.primesBE
#check Asymptotics.IsTheta
