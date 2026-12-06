/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.IntegerDivisibility

/-!
# Theorem 1.1.3

For all `a b : ℤ`, `a ∣ b` and `b ∣ a` if and only if `a = b` or `a = -b`; in particular,
`a ∣ 1` if and only if `a = 1` or `a = -1`.

The first statement specializes the generic mutual-divisibility criterion
`dvd_dvd_iff_associated` through `Int.associated_iff`; the second specializes it with `b = 1`
through `isUnit_iff_dvd_one` and `Int.isUnit_iff`.
-/

#check Int.dvd_antisymm_iff_eq_or_eq_neg
#check Int.dvd_one_iff_eq_or_eq_neg_one
