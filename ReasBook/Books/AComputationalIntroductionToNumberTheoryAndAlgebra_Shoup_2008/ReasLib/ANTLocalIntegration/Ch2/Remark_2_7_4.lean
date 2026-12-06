/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_1
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Remark 2.7.4: distinct powers and periodicity of the powers of a unit

Source (Shoup, §2.7): if `α ∈ Z*_n` has multiplicative order `k`, the first `k` powers
`α ^ 0, α ^ 1, …, α ^ (k - 1)` are distinct, and every other power repeats this pattern.

The unit group `Z*_n` is `(ZMod n)ˣ`, and Definition 2.7.1 identifies the multiplicative order of
`α` with `orderOf α`. The distinctness clause is mathlib's `pow_injOn_Iio_orderOf`; the repetition
clause is the congruence criterion `IsOfFinOrder.pow_eq_pow_iff_modEq` (natural exponents) and
`zpow_eq_zpow_iff_modEq` (integer exponents), available since `(ZMod n)ˣ` is finite.
-/

public section

/-- Remark 2.7.4 (1): if `α` is a unit modulo `n` with multiplicative order `orderOf α`, then the
first `orderOf α` powers `α ^ 0, α ^ 1, …, α ^ (orderOf α - 1)` are pairwise distinct. -/
theorem pow_injOn_Iio_orderOf_units (n : ℕ) (α : (ZMod n)ˣ) :
    (Set.Iio (orderOf α)).InjOn (α ^ ·) :=
  sorry

/-- Remark 2.7.4 (2): any two powers of `α` agree exactly when their exponents are congruent
modulo the multiplicative order of `α`; in particular every power of `α` repeats one of
`α ^ 0, α ^ 1, …, α ^ (orderOf α - 1)`. -/
theorem pow_eq_pow_iff_modEq_units (n : ℕ) (α : (ZMod n)ˣ) (i j : ℕ) :
    α ^ i = α ^ j ↔ i ≡ j [MOD orderOf α] :=
  sorry

/-- Remark 2.7.4 (3): with integer exponents, two powers of `α` agree exactly when the exponents
are congruent modulo the multiplicative order of `α`. -/
theorem zpow_eq_zpow_iff_modEq_units (n : ℕ) (α : (ZMod n)ˣ) (i j : ℤ) :
    α ^ i = α ^ j ↔ i ≡ j [ZMOD orderOf α] :=
  sorry

end
