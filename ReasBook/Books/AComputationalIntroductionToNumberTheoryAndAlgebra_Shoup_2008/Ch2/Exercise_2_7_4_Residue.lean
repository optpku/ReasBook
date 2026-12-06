/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_7_4_Repunit

/-!
# Repunits modulo `p`

The residue-ring bridge behind Shoup's Exercise 2.29 (item Exercise 2.7.4): if the residue of `10`
modulo `p` has period dividing `m`, then the `n`-th repunit is `0` in `ZMod p` exactly when the
period `m` divides `n`. For `p ≠ 2, 5` the factor `9` is a unit modulo `p`, so vanishing of
`9 * repunit n` is equivalent to vanishing of `repunit n`.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace Nat

/-- If m is the multiplicative order of 10 modulo p, then the source's
n-digit number of nines vanishes exactly when m divides n. -/
theorem nine_mul_repunit_eq_zero_mod_iff {p m : ℕ} [NeZero p] (hm : 0 < m)
    (horder : orderOf (10 : ZMod p) = m) (n : ℕ) :
    ((9 * repunit n : ℕ) : ZMod p) = 0 ↔ m ∣ n :=
  sorry

/-- Any positive period gives infinitely many source numbers divisible by p. -/
theorem infinite_nine_mul_repunit_eq_zero_mod_of_pow_eq_one {p m : ℕ} [NeZero p]
    (hm : 0 < m) (h10 : (10 : ZMod p) ^ m = 1) :
    {n : ℕ | 1 ≤ n ∧ ((9 * repunit n : ℕ) : ZMod p) = 0}.Infinite :=
  sorry

end Nat

end
