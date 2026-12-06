/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_22
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1

/-!
# Exercise 21.2.1: step 1 of Algorithm AKS uses the perfect-power test of Exercise 3.31

Shoup, Section 21.2, remark on Fig. 21.1:

> In step 1, we can use the algorithm for perfect-power testing discussed in Exercise 3.31.

Step 1 of Fig. 21.1 reads: on input `n > 1`, if `n` is of the form `a ^ b` for integers `a > 1` and
`b > 1`, return `false`. This is exactly the *perfect power* notion of Exercise 3.31, whose reusable
owner `Nat.IsPerfectPower`, decision criterion `Nat.isPerfectPower_iff_exists_exponent`, and
least-base/exponent output `Nat.leastPerfectPowerBase`, `Nat.maxPerfectPowerExponent` live in the
directly importable module `Ch3.Exercise_3_7_22`. The present item records the single source-facing
bridge `AKS.IsStepOneReject`, the step-1 rejection predicate, together with its witness unfolding
`AKS.IsStepOneReject_iff`; the Exercise 3.31 API itself is recorded only through `#check` lines.

Note that the step-1 condition is the general perfect power (`a > 1` need not be prime), not the
prime-power notion `IsPrimePow`: at `n = 36 = 6 ^ 2` the input is of the required form although `36`
is not a prime power. The plain unfolding of this bridge is also the labelled clause
`AKS.isPerfectPower_stepOne_spec` of `Ch21.Remark_21_2_1`; it is not duplicated here.
-/

public section

namespace AKS

/-- Exercise 21.2.1: step 1 of Algorithm AKS rejects an input `n` exactly when `n` is a perfect
power in the sense of Exercise 3.31, i.e. `Nat.IsPerfectPower n`. This is the source-facing bridge
identifying step 1's rejection branch with the perfect-power testing algorithm of Exercise 3.31;
its witness unfolding is `AKS.IsStepOneReject_iff`. -/
def IsStepOneReject (n : ℕ) : Prop :=
  Nat.IsPerfectPower n

end AKS

end

namespace AKS

/-- Exercise 21.2.1 (unfolding): step 1 of Algorithm AKS rejects `n` exactly when `n > 1` and
`n = a ^ b` for some integers `a > 1`, `b > 1`. This is the witness form the Exercise 3.31
perfect-power test discharges, matching `Nat.isPerfectPower_iff`. -/
public theorem IsStepOneReject_iff (n : ℕ) :
    IsStepOneReject n ↔ 1 < n ∧ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n :=
  sorry

end AKS

public section

-- Canonical reuse anchors for this item: the Exercise 3.31 perfect-power owner and its decision,
-- least-base, and exponent-output API, together with the new step-1 rejection predicate.
#check Nat.IsPerfectPower
#check Nat.isPerfectPower_iff_exists_exponent
#check Nat.perfectPowerExponentRange
#check Nat.isPerfectPowerExponent
#check Nat.leastPerfectPowerBase
#check Nat.leastPerfectPowerBase_spec
#check Nat.leastPerfectPowerBase_min
#check Nat.maxPerfectPowerExponent
#check Nat.maxPerfectPowerExponent_spec
#check Nat.nthRoot
#check Nat.exists_pow_eq_iff'
#check AKS.IsStepOneReject
#check AKS.IsStepOneReject_iff

end
