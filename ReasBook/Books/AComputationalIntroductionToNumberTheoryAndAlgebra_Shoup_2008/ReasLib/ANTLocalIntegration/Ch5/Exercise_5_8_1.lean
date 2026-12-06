/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_8_1_QuantitativeBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_8_1_LeastPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Exercise 5.8.1 / Theorem 5.23: the rigorous upper bound on the least prime in a progression

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"): the paragraph introducing Theorem 5.23 observes first that the arithmetic
progression with first term `a` and common difference `d` *"is"* the residue class
`{p ≡ a (mod d)}` and that the conjecture on `π(x; d, a)` "can also be used to get an upper bound on
the least prime `p ≡ a (mod d)`"; it then records the theorem quoted below, the best rigorously
proven bound on the smallest prime in an arithmetic progression.

The source-facing statements live here; the quantitative bound's canonical `ℕ`-residue owner and its
integer bridges are owned by `Ch5.Exercise_5_8_1_QuantitativeBound`, and the chosen least-prime datum
`Nat.leastPrimeInAP` by `Ch5.Exercise_5_8_1_LeastPrime`.
-/

-- Reused canonical owners — Dirichlet's infinitude of primes in a residue class in
-- `Mathlib.NumberTheory.LSeries.PrimesInAP`, the residue-class prime count of the sibling §5.5.4
-- item (`Nat.primesInAP`), and the chapter's arithmetic-progression carrier with its
-- residue-class bridge (from `Ch5.Definition_5_8_1`).
#check @Nat.forall_exists_prime_gt_and_modEq
#check @Nat.infinite_setOf_prime_and_modEq
#check @Nat.forall_exists_prime_gt_and_zmodEq
#check @Nat.primesInAP
#check @Int.arithmeticProgression
#check @Int.mem_arithmeticProgression_iff_modEq

-- Foundation owners of Exercise 5.8.1 / Theorem 5.23 (referenced below by label suffix).
#check @Nat.exists_prime_modEq_le_const_mul
#check @Nat.exists_prime_zmodEq_le_const_mul
#check @Int.exists_prime_in_arithmeticProgression_le_const_mul
#check @Nat.leastPrimeInAP
#check @Nat.leastPrimeInAP_spec
#check @Nat.leastPrimeInAP_le

@[expose] public section

/-- Exercise 5.8.1 (1) / Theorem 5.23 (Shoup, §5.5.4): there is a constant `c > 0` such that for every
modulus `d ≥ 2` and every residue `a` coprime to `d`, the least prime `p ≡ a (mod d)` satisfies
`p ≤ c · d^(11/2)`. The least prime is the chapter's `Nat.leastPrimeInAP d a`; the source's `a ∈ ℤ`
reading is stated as `Exercise 5.8.1 (2)` and its progression-carrier reading as
`Exercise 5.8.1 (3)`. -/
theorem exists_leastPrimeInAP_le_const_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℕ, a.Coprime d →
      (Nat.leastPrimeInAP d a : ℝ) ≤ C * (d : ℝ) ^ (11 / 2 : ℝ) :=
  sorry

-- Exercise 5.8.1 (2) / Theorem 5.23 (Shoup, §5.5.4), integer-residue reading: the source's
-- `a ∈ ℤ` form, `(p : ℤ) ≡ a [ZMOD d]`, is owned by the foundation bridge
-- `Nat.exists_prime_zmodEq_le_const_mul` (no duplicate declaration here).
#check @Nat.exists_prime_zmodEq_le_const_mul

-- Exercise 5.8.1 (3) / Theorem 5.23 (Shoup, §5.5.4), progression-carrier reading: the bound over
-- the chapter's `Int.arithmeticProgression a d` carrier is owned by the foundation bridge
-- `Int.exists_prime_in_arithmeticProgression_le_const_mul` (no duplicate declaration here).
#check @Int.exists_prime_in_arithmeticProgression_le_const_mul

end
