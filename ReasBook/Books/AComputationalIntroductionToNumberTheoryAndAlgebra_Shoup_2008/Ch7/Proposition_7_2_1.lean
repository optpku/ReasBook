/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.IsField
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_2_1

/-!
# Proposition 7.2.1: units are not zero divisors; fields are integral domains

Shoup, §7.1.2 (source lines 10386-10388), immediately after the definitions of zero divisor and
integral domain:

> Note that if `a` is a unit in `R`, it cannot be a zero divisor (if `a * b = 0`, then multiplying
> both sides of this equation by `a⁻¹` yields `b = 0`). In particular, it follows that every field
> is an integral domain.

The reusable owners already exist and are reused rather than redeclared: mathlib's `IsUnit` for
"unit", `IsUnit.mul_right_eq_zero` / `IsUnit.mul_left_eq_zero` for the cancellation-by-the-inverse
step, `IsUnit.mem_nonZeroDivisors` for the unit/non-zero-divisor separation, and the project's
`Ch7.IsZeroDivisor` (`Ch7/Remark_7_2_1.lean`, bridged to `nonZeroDivisors` by `Definition 7.2.1`).
The field half is mathlib's `Field.isDomain`, exposed here as a named canonical instance so that
later stages can infer `IsDomain K` directly. The declarations below are therefore thin
source-facing bridges: the headline "a unit cannot be a zero divisor" claim, the annihilator
mechanism of the proof, and the field consequence. All bodies are `:= sorry`: this is the statement
stage.
-/

public section

universe u

namespace Ch7

/-- **Proposition 7.2.1** (1). In a commutative ring `R`, a unit `a` cannot be a zero divisor: any
non-zero element `b` is not annihilated by `a` on the left, i.e. `¬ IsZeroDivisor a`. -/
theorem proposition_7_2_1_not_isZeroDivisor_of_isUnit {R : Type u} [CommRing R] (a : R)
    (h : IsUnit a) : ¬ IsZeroDivisor a :=
  sorry

/-- **Proposition 7.2.1** (1). Noncommutative variant of the headline claim, kept in the source's
literal right-annihilator form `a * b = 0`: over an arbitrary ring `R`, if `a` is a unit then there
is no non-zero `b` with `a * b = 0`, i.e. `¬ ∃ b : R, b ≠ 0 ∧ a * b = 0`. -/
theorem proposition_7_2_1_not_isZeroDivisor_of_isUnit' {R : Type u} [Ring R] (a : R)
    (h : IsUnit a) : ¬ ∃ b : R, b ≠ 0 ∧ a * b = 0 :=
  sorry

/-- **Proposition 7.2.1** (2). The mechanism of the source's proof, exposed as cancellation by the
inverse: in a commutative ring, if `a` is a unit then `a * b = 0` if and only if `b = 0`. This is
mathlib's `IsUnit.mul_right_eq_zero`; the source's "multiplying both sides by `a⁻¹`" is the inverse
witness behind `IsUnit`. -/
theorem proposition_7_2_1_isUnit_mul_eq_zero_iff {R : Type u} [CommRing R] {a b : R}
    (h : IsUnit a) : a * b = 0 ↔ b = 0 :=
  sorry

/-- Named canonical instance form of the "in particular" clause, so that `IsDomain K` is available
by typeclass inference for every field `K`; the underlying fact is mathlib's `Field.isDomain`. -/
instance proposition_7_2_1_field_isDomain_instance {K : Type u} [Field K] : IsDomain K :=
  Field.isDomain

/-- **Proposition 7.2.1** (3). The "in particular" clause: every field is an integral domain. For a
field `K`, `IsDomain K` holds; this is the labeled source-facing restatement of the named instance
`proposition_7_2_1_field_isDomain_instance` (mathlib's `Field.isDomain`). -/
theorem proposition_7_2_1_field_isDomain {K : Type u} [Field K] : IsDomain K :=
  inferInstance

end Ch7

end

-- Canonical mathlib owners reused by Proposition 7.2.1, plus the source-facing bridge declarations.
#check @IsUnit
#check @IsUnit.mul_right_eq_zero
#check @IsUnit.mul_left_eq_zero
#check @IsUnit.mem_nonZeroDivisors
#check @Field.isDomain
#check @IsField.isDomain
#check @Ch7.IsZeroDivisor
#check @Ch7.proposition_7_2_1_not_isZeroDivisor_of_isUnit
#check @Ch7.proposition_7_2_1_not_isZeroDivisor_of_isUnit'
#check @Ch7.proposition_7_2_1_isUnit_mul_eq_zero_iff
#check @Ch7.proposition_7_2_1_field_isDomain
#check @Ch7.proposition_7_2_1_field_isDomain_instance
