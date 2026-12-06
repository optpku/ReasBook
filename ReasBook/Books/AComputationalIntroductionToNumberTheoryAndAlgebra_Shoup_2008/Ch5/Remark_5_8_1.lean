/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_10_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_10_6

/-!
# Remark 5.8.1: infinitude of primes in the residue classes `1` and `3` modulo `4`

Source (Shoup, §5.5.4, "Primes in arithmetic progressions", immediately preceding Theorem 5.20):
Theorems 2.35 and 2.36 prove that there are infinitely many primes `p ≡ 1 (mod 4)` and infinitely
many primes `p ≡ 3 (mod 4)`; the remark points out that both are special cases of a much more
general result, namely Dirichlet's theorem on primes in an arithmetic progression.

This item introduces no new mathematical owner. The general result is the chapter's Theorem 5.8.1,
`Int.infinite_primes_modEq`, whose canonical mathlib counterpart is
`Nat.infinite_setOf_prime_and_modEq` in `Mathlib.NumberTheory.LSeries.PrimesInAP`. The two cited
mod-`4` conclusions are recorded below as concrete evaluations of that general theorem, not as
fresh declarations.
-/

namespace Int

-- Remark 5.8.1: the general result of which both cited statements are special cases. For a
-- positive common difference `d` and a residue `a` coprime to `d`, infinitely many primes are
-- congruent to `a` modulo `d`; without coprimality the conclusion fails.
#check @Int.infinite_primes_modEq

-- Remark 5.8.1, continued: the canonical mathlib owner of the general result, together with its
-- "arbitrarily large" formulation.
#check @Nat.infinite_setOf_prime_and_modEq
#check @Nat.frequently_atTop_prime_and_modEq

-- Remark 5.8.1 (1): the evaluation at `a = 1`, `d = 4`, giving Theorem 2.35, i.e. infinitely many
-- primes `p ≡ 1 (mod 4)`.
#check (Int.infinite_primes_modEq (a := 1) (d := 4) (by norm_num) (by decide))

-- Remark 5.8.1 (2): the evaluation at `a = 3`, `d = 4`, giving Theorem 2.36, i.e. infinitely many
-- primes `p ≡ 3 (mod 4)`.
#check (Int.infinite_primes_modEq (a := 3) (d := 4) (by norm_num) (by decide))

-- Remark 5.8.1: the Chapter 2 statements for Theorems 2.35 and 2.36, over `ℕ`.
#check @infinite_setOf_prime_modEq_one_mod_four
#check @infinite_setOf_prime_modEq_three_mod_four

end Int
