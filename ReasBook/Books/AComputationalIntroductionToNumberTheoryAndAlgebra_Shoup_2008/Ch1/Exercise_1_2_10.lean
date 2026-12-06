/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Frobenius.Criterion

/-!
# Exercise 1.2.10

Let `a`, `b`, `c` be positive integers satisfying `gcd(a, b) = 1` and
`c ≥ (a - 1) * (b - 1)`. Then there exist non-negative integers `s`, `t` such that
`c = a * s + b * t`.

The reusable criterion is owned by
`Nat.exists_add_mul_eq_of_gcd_eq_one_of_mul_pred_le` in
`ReasLib/NumberTheory/Frobenius/Criterion.lean`; it rests on the canonical mathlib theorem
`Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le` (divisibility hypothesis instead of
coprimality).
-/

public section

/- Exercise 1.2.10: for coprime `a`, `b : ℕ` and `(a - 1) * (b - 1) ≤ c`, there are `s t : ℕ` with
`a * s + b * t = c`. -/
#check (Nat.exists_add_mul_eq_of_gcd_eq_one_of_mul_pred_le :
  ∀ (a b c : ℕ), a.Coprime b → (a - 1) * (b - 1) ≤ c → ∃ s t : ℕ, a * s + b * t = c)

end

-- Canonical mathlib API underlying the exercise:
#check Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le
#check Nat.coprime_iff_gcd_eq_one
