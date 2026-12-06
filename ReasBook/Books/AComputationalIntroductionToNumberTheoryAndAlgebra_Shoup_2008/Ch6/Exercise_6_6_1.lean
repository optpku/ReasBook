/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_6_2

/-!
# Exercise 6.6.1

Exercise 6.6.1 (Shoup, §6.6, p. 163) is a pointing passage: it announces that the proof of
Theorem 6.45 is broken into two lemmas, the first proving the existence part and the second the
uniqueness part, and notes that a later exercise asks for the equivalence of Theorem 6.44 and
Theorem 6.45. It states no proposition of its own.

The two halves of Theorem 6.45 are the invariant-factor existence and uniqueness statements of
`Ch6.Theorem_6_6_2`, together with their prime-power counterparts from `Ch6.Theorem_6_6_1`.
The equivalence task itself, "that is, show that each one implies the other", is
Exercise 6.6.2 (Shoup, Exercise 6.47).
-/

public section

universe u v

namespace Ch6

-- Exercise 6.6.1 (Shoup §6.6): pointer to the two halves of Theorem 6.45;
-- the Theorem 6.44 ↔ Theorem 6.45 equivalence is Exercise 6.6.2 (Shoup 6.47).
#check @Ch6.primePowerFactorization_exists
#check @Ch6.primePowerFactorization_unique_of_addEquiv
#check @Ch6.finiteAbelian_invariantFactors_with_exponent
#check @Ch6.finiteAbelian_invariantFactors_with_exponent_unique

end Ch6

end
