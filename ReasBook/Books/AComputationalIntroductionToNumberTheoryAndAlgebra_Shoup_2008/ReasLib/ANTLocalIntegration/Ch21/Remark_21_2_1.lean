/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_22

/-!
# Remark 21.2.1: implementation remarks on Algorithm AKS

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 567.






The step-1 test is the canonical owner `Nat.IsPerfectPower` (Exercise 3.31), whose unfolding
specification is `Nat.isPerfectPower_iff`. The step-2 order branch is the named bridge
`AKS.orderOf_dvd_iff_modEq`, declared in the directly importable foundation module
`Ch21.Remark_21_2_1_Admissibility`: the multiplicative order of `[n]_r ∈ Z_r^*` is the least
positive exponent, so it divides `k` exactly when `n ^ k ≡ 1 [MOD r]`. The step-2 predicate
itself is `AKS.IsAdmissible` in the same foundation module.

The remark has two independent clauses, recorded below with the label suffixes `(1)` and `(2)`.
-/

public section

namespace AKS

/-- Remark 21.2.1 (1): step 1 of Algorithm AKS may use the Exercise 3.31 perfect-power testing
algorithm, i.e. the notion `Nat.IsPerfectPower n`. This is the canonical specification
`Nat.isPerfectPower_iff`. -/
theorem isPerfectPower_stepOne_spec (n : ℕ) :
    Nat.IsPerfectPower n ↔ 1 < n ∧ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n :=
  sorry

/-- Remark 21.2.1 (2): the step-2 multiplicative-order computation, done by brute force after
verifying `gcd(n, r) = 1` by forming `[n]_r ∈ Z_r^*` as `ZMod.unitOfCoprime n h`: successive powers
`n ^ k` modulo `r` reach `1` exactly when `k` is a multiple of the order, the least positive such
`k`. -/
theorem orderOf_dvd_iff_modEq_stepTwo (n r k : ℕ) (hr : 1 < r) (h : n.Coprime r) :
    orderOf (ZMod.unitOfCoprime n h) ∣ k ↔ n ^ k ≡ 1 [MOD r] :=
  sorry

end AKS

end
