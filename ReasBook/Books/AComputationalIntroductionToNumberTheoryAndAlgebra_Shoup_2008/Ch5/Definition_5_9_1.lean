/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.SophieGermain

/-!
# Definition 5.9.1: Sophie Germain primes

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"): a Sophie Germain prime is a prime `p` such that `2 * p + 1` is also prime.

The reusable owner of this notion is the predicate `Nat.SophieGermainPrime p`, a plain `Prop` on `ℕ`
built directly on mathlib's `Nat.Prime`, together with its companion API, all living in
`ReasLib.NumberTheory.SophieGermain`. This source-facing file is a thin bridge that records the
source label and checks the complete expected types of that owner and its companion declarations.
-/

namespace Nat

@[expose] public section

/-
Definition 5.9.1: a Sophie Germain prime is a prime `p` such that `2 * p + 1` is also prime.
-/
#check (SophieGermainPrime : ℕ → Prop)
#check (SophieGermainPrime_def : ∀ p : ℕ, SophieGermainPrime p ↔ Nat.Prime p ∧ Nat.Prime (2 * p + 1))
#check (SophieGermainPrime.prime : ∀ {p : ℕ}, SophieGermainPrime p → Nat.Prime p)
#check (SophieGermainPrime.safe_prime : ∀ {p : ℕ}, SophieGermainPrime p → Nat.Prime (2 * p + 1))
#check (SophieGermainPrime.mk : ∀ {p : ℕ}, Nat.Prime p → Nat.Prime (2 * p + 1) → SophieGermainPrime p)
#check (sophieGermainPrime_two : SophieGermainPrime 2)
#check (sophieGermainPrime_three : SophieGermainPrime 3)
#check (not_sophieGermainPrime_seven : ¬ SophieGermainPrime 7)

end

end Nat
