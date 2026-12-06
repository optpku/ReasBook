/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_1

/-!
# The rigorous upper bound on the least prime in an arithmetic progression

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4
("Primes in arithmetic progressions"), Theorem 5.23: there is a constant `c` such that for all
`a, d ∈ ℤ` with `d ≥ 2` and `gcd(a, d) = 1`, the least prime `p ≡ a (mod d)` is at most
`c · d^(11/2)`. The source presents this as *"the best rigorously proven upper bound on the smallest
prime in an arithmetic progression"*.

This module owns the quantitative bound as a constant-existential `Prop`: the two readings that
match the source are the canonical `ℕ`-residue form `exists_prime_modEq_le_const_mul` (which the
chapter's §5.5.4 items use throughout) and the integer-residue bridge
`exists_prime_zmodEq_le_const_mul`. Both are stated directly as the existence of a bounded prime in
the class, keeping the statement total and avoiding a partial-choice owner as the root of the API;
the chosen-least-prime packaging lives in the sibling module
`Ch5.Exercise_5_8_1_LeastPrime`.
-/

namespace Nat

@[expose] public section

/-- Theorem 5.23 (Shoup, §5.5.4), `ℕ`-residue form: there is a constant `c > 0` such that for every
modulus `d ≥ 2` and every residue `a < d` coprime to `d`, there is a prime `p` with `p ≡ a (mod d)`
and `p ≤ c · d^(11/2)`. This is the source's *"the least prime `p ≡ a (mod d)` is at most
`c · d^(11/2)`"*, stated on the canonical residue surface `p ≡ a [MOD d]` as the existence of a
bounded prime in the class. -/
theorem exists_prime_modEq_le_const_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℕ, a < d → a.Coprime d →
      ∃ p : ℕ, p.Prime ∧ p ≤ C * (d : ℝ) ^ (11 / 2 : ℝ) ∧ p ≡ a [MOD d] :=
  sorry

/-- Theorem 5.23 (Shoup, §5.5.4), integer-residue bridge: there is a constant `c > 0` such that for
every modulus `d ≥ 2` and every integer `a` coprime to `d`, there is a prime `p` with
`p ≡ a (mod d)` and `p ≤ c · d^(11/2)`. This restates the source's `a ∈ ℤ` reading of *"the least
prime `p ≡ a (mod d)`"* through the integer congruence `(p : ℤ) ≡ a [ZMOD d]`, matching the
chapter's `Int.ModEq` notation. -/
theorem exists_prime_zmodEq_le_const_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℤ, IsCoprime a (d : ℤ) →
      ∃ p : ℕ, p.Prime ∧ p ≤ C * (d : ℝ) ^ (11 / 2 : ℝ) ∧ (p : ℤ) ≡ a [ZMOD d] :=
  sorry

end

end Nat

namespace Int

@[expose] public section

/-- Theorem 5.23 (Shoup, §5.5.4), progression-carrier bridge: there is a constant `c > 0` such that
for every common difference `d ≥ 2` and every first term `a` coprime to `d`, the arithmetic
progression `Int.arithmeticProgression a d` contains a prime integer `p` with
`p ≤ c · d^(11/2)`. This is the source's bound over the chapter's progression carrier, so
downstream §5.5.4 work phrased as *"the least prime in the progression `a + d · m`"* can consume the
bound without re-deriving the residue-class translation. -/
theorem exists_prime_in_arithmeticProgression_le_const_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℤ, IsCoprime a (d : ℤ) →
      ∃ p : ℤ, 0 < p ∧ Prime p ∧ (p : ℝ) ≤ C * (d : ℝ) ^ (11 / 2 : ℝ) ∧
        p ∈ arithmeticProgression (a % (d : ℤ)) d :=
  sorry

end

end Int
