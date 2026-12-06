/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Choose.Dvd
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.BinomialDivisibility

/-!
# Exercise 1.2.7: `p` divides the binomial coefficient `p.choose k` for `0 < k < p`

The source (printed there as Exercise 1.14, in Section 1.2 on ideals and greatest common divisors)
lets `p` be a prime and `k` an integer with `0 < k < p`, and asks to show that the binomial
coefficient `(p choose k) = p! / (k! * (p - k)!)` — an integer by §A2 — is divisible by `p`.

The reusable statement lives in the shared owner `ReasLib/NumberTheory/BinomialDivisibility.lean` in
the source's own hypothesis form `0 < k`; the entry below checks that owner against the complete
expected type. The source's displayed factorial quotient and its integrality remark, together with
the general theorem of which this is a case and the canonical hypothesis form `k ≠ 0`, are recorded
in the closing canonical-API block rather than re-created as root owners.
-/

public section

/-
Exercise 1.2.7
-/
#check (Nat.Prime.dvd_choose_self_of_pos :
  ∀ {p k : ℕ}, Nat.Prime p → 0 < k → k < p → p ∣ p.choose k)

-- Canonical mathlib API underlying the exercise: the reuse target `Nat.Prime.dvd_choose_self`
-- (its `k ≠ 0` hypothesis is the source's `0 < k` via `Nat.pos_iff_ne_zero`), its general parent
-- `Nat.Prime.dvd_choose` (this item is the case `b = p`, `a = k`), the source's displayed
-- factorial quotient `Nat.choose_eq_factorial_div_factorial`, and the parenthetical integrality of
-- that quotient `Nat.factorial_mul_factorial_dvd_factorial`.
#check Nat.Prime.dvd_choose_self
#check Nat.Prime.dvd_choose
#check Nat.choose_eq_factorial_div_factorial
#check Nat.factorial_mul_factorial_dvd_factorial
#check Nat.pos_iff_ne_zero

end
