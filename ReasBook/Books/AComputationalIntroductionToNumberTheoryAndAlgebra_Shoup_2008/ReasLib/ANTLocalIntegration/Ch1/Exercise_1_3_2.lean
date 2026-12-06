/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Coprime.Lemmas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_6_PairwiseRelPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Exercise_1_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_6
public import Mathlib.Data.Rat.Defs

/-!
# Exercise 1.3.2: a product of pairwise relatively prime divisors divides `n`

Let `n` be an integer, and let `{aᵢ}ᵢ₌₁ᵏ` be a pairwise relatively prime family of integers, each
`aᵢ` dividing `n`. Then the product `∏ i, a i` divides `n`. In this book, "pairwise relatively
prime" means `Int.gcd (a i) (a j) = 1` for `i ≠ j` (Definition 1.3.6).

The substantive theorem is already owned by mathlib as
`Fintype.prod_dvd_of_isRelPrime` (and `Finset.prod_dvd_of_isRelPrime` for finite subsets),
stated over any `CommMonoid` with `DecompositionMonoid` for the abstract predicate
`IsRelPrime`. This item therefore records only the source-faithful `ℤ` bridges, against the
project's family-level predicate `Int.IsPairwiseRelPrime` and against the book's literal gcd
condition.
-/

public section

namespace Int

/-- Exercise 1.3.2. If `{aᵢ}ᵢ₌₁ᵏ` is a pairwise relatively prime family of integers and each
`aᵢ` divides `n`, then the product `∏ i, a i` divides `n`. The family is the function
`a : Fin k → ℤ`, and pairwise relative primality is the project predicate
`Int.IsPairwiseRelPrime a`. -/
theorem prod_dvd_of_pairwise_relPrime {k : ℕ} (a : Fin k → ℤ) (n : ℤ)
    (h : IsPairwiseRelPrime a) (hdiv : ∀ i, a i ∣ n) :
    (∏ i, a i) ∣ n := sorry

end Int

-- Canonical owners reused by this exercise (documentation, not new declarations).
#check @Fintype.prod_dvd_of_isRelPrime
#check @Finset.prod_dvd_of_isRelPrime
#check @Int.isPairwiseRelPrime_iff_gcd_eq_one
-- The literal gcd form (with hypothesis `∀ i j, i ≠ j → Int.gcd (a i) (a j) = 1`) is
-- already owned by the dependency below, so it is not redeclared in this file.
#check @Int.prod_dvd_of_pairwise_gcd_eq_one

/-! The Job label repeats the surrounding discussion and printed Exercise 1.19.
The next exercise in the book, Exercise 1.20, gives the four lcm identities below.
The fraction statements retain the mathematical content of the repeated paragraph. -/
@[expose] public section
namespace Int

theorem fraction_reduction_by_gcd (a b : ℤ) (hb : b ≠ 0) :
    let d : ℤ := Int.gcd a b
    let a0 := a / d
    let b0 := b / d
    b0 ≠ 0 ∧ Int.gcd a0 b0 = 1 ∧
      (a : ℚ) / (b : ℚ) = (a0 : ℚ) / (b0 : ℚ) := by sorry

theorem fraction_representation_multiple (a0 b0 a1 b1 : ℤ)
    (hb0 : b0 ≠ 0) (hb1 : b1 ≠ 0) (hcop : Int.gcd a0 b0 = 1)
    (h : (a1 : ℚ) / (b1 : ℚ) = (a0 : ℚ) / (b0 : ℚ)) :
    ∃ c : ℤ, c ≠ 0 ∧ a1 = a0*c ∧ b1 = b0*c := by sorry

theorem reduced_fraction_unique_up_to_sign (a0 b0 a1 b1 : ℤ)
    (hb0 : b0 ≠ 0) (hb1 : b1 ≠ 0) (hc0 : Int.gcd a0 b0 = 1) (hc1 : Int.gcd a1 b1 = 1)
    (h : (a1 : ℚ) / (b1 : ℚ) = (a0 : ℚ) / (b0 : ℚ)) :
    (a1 = a0 ∧ b1 = b0) ∨ (a1 = -a0 ∧ b1 = -b0) := by sorry

/-- Printed Exercise 1.20, parts (a) through (d). -/
theorem lcm_identities_exercise_1_20 (a b c : ℤ) :
    Int.lcm a b = Int.lcm b a ∧
      (Int.lcm a b = a.natAbs ↔ b ∣ a) ∧
      Int.lcm a a = a.natAbs ∧ Int.lcm a 1 = a.natAbs ∧
      Int.lcm (c*a) (c*b) = c.natAbs * Int.lcm a b := by sorry
end Int
