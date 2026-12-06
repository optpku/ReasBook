/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.IntegerDivisibility

/-!
# Theorem 1.1.1: elementary properties of divisibility on `ℤ`

For all integers `a, b, c`:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 19.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 19.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 19.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 19.

(v) `a ∣ b` and `b ∣ c` imply `a ∣ c`.

Each clause is a canonical fact about the divisibility relation; the labeled entries
below keep the source's integer domain and direction, while the generic library
owners are recorded in the canonical-reuse block:
`dvd_refl`, `one_dvd`, `dvd_zero`, `zero_dvd_iff`, `neg_dvd`, `dvd_neg`, `dvd_add`, and
`instIsTransDvd`. The item content's clause (i) is malformed; the source reads `a ∣ a`, `1 ∣ a`.
-/

#check Int.dvd_self
#check Int.one_dvd_int
#check Int.dvd_zero_int
#check Int.zero_dvd_iff_eq_zero
#check Int.dvd_iff_neg_dvd
#check Int.neg_dvd_iff_dvd_neg
#check Int.dvd_add_of_dvd
#check Int.dvd_of_dvd_of_dvd

-- Theorem 1.1.1 (canonical reuse): the generic library owners of the clauses above.
#check @dvd_refl
#check @one_dvd
#check @dvd_zero
#check @zero_dvd_iff
#check @neg_dvd
#check @dvd_neg
#check @dvd_add
#check @instIsTransDvd
