/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.IntegerDivisibility

/-!
# Theorem 1.1.2: size bounds for divisors of a nonzero integer

If `a ∣ b` and `b ≠ 0`, then `1 ≤ |a| ≤ |b|`.  The absolute value `|·|` of an
integer is rendered as `Int.natAbs`, the canonical natural-valued absolute value
satisfying `|x| = x.natAbs` (`Int.abs_eq_natAbs`).

The source proof (write `b = a * z`, note `z ≠ 0`, and use `|a| ≤ |a| * |z| = |b|`)
is proof guidance only.  The two inequalities are stated as separate atomic clauses.
-/

#check Int.one_le_natAbs_of_dvd
#check Int.natAbs_le_of_dvd
