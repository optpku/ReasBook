/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.NonZeroDivisors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_2_1

/-!
# Theorem 7.2.1 (source Theorem 7.3): cancellation avoiding zero divisors

Shoup, §7.1.2 (source lines 10406-10409):

> If `R` is a ring, and `a`, `b`, `c ∈ R` such that `a ≠ 0` and `a` is not a zero divisor, then
> `a * b = a * c` implies `b = c`.

The source's "`a` is not a zero divisor" is the project predicate `Ch7.IsZeroDivisor a`
(`Ch7.Remark_7_2_1`), bridged to mathlib's canonical submonoid by
`Ch7.definition_7_2_1_isZeroDivisor_iff`. The two declarations below are thin source-facing bridges
from that element-level hypothesis to the shipped cancellation owners `mul_left_cancel₀` and
`mul_cancel_left_mem_nonZeroDivisors`; no new primitive owner is introduced. The source retains the
explicit side condition `a ≠ 0`, which is not derivable from `¬ IsZeroDivisor a` in the
right-annihilator model, so it is kept as a hypothesis rather than replaced by a
`NoZeroDivisors`/`IsLeftCancelMulZero` class assumption. All bodies are `:= sorry`: this is the
statement stage.
-/

public section

universe u

namespace Ch7

/-- **Theorem 7.2.1**. Cancellation avoiding zero divisors, in the source's own vocabulary: if `R`
is a ring, `a`, `b`, `c ∈ R`, with `a ≠ 0` and `a` not a zero divisor (`¬ IsZeroDivisor a`), then
`a * b = a * c` implies `b = c`. The shipped owner behind this bridge is `mul_left_cancel₀`
(via `IsLeftCancelMulZero` on `nonZeroDivisors`). -/
theorem thm_7_2_1_cancel_of_not_isZeroDivisor {R : Type u} [Ring R] (a b c : R) (ha : a ≠ 0)
    (h : ¬ IsZeroDivisor a) (hab : a * b = a * c) : b = c :=
  by
    by_contra hn
    have ht : a * (b - c) = 0 := by rw [mul_sub, hab, sub_self]
    exact h ⟨ha, b - c, sub_ne_zero.mpr hn, Or.inl ht⟩

/-- Companion to Theorem 7.2.1 in the canonical-owner vocabulary: the same cancellation with the
"not a zero divisor" hypothesis carried by membership in mathlib's submonoid,
`a ∈ nonZeroDivisors R`. The two forms are interchangeable through
`Ch7.definition_7_2_1_isZeroDivisor_iff`. -/
theorem thm_7_2_1_cancel_of_mem_nonZeroDivisors {R : Type u} [Ring R] (a b c : R) (ha : a ≠ 0)
    (h : a ∈ nonZeroDivisors R) (hab : a * b = a * c) : b = c :=
  (mul_cancel_left_mem_nonZeroDivisors h).mp hab

end Ch7

end

-- Canonical mathlib owners reused by Theorem 7.2.1, plus the source-facing bridge declarations.
#check @nonZeroDivisors
#check @mul_left_cancel₀
#check @IsLeftCancelMulZero
#check @IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
#check @mul_cancel_left_mem_nonZeroDivisors
#check @isLeftRegular_iff_right_eq_zero_of_mul
#check @Ch7.IsZeroDivisor
#check @Ch7.definition_7_2_1_isZeroDivisor_iff
#check @Ch7.thm_7_2_1_cancel_of_not_isZeroDivisor
#check @Ch7.thm_7_2_1_cancel_of_mem_nonZeroDivisors
