/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.NonZeroDivisors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Remark_7_2_1

/-!
# Definition 7.2.1: zero divisors

Shoup, §7.1.2 (source line ~10384):

> Let `R` be a ring. If `a` and `b` are non-zero elements of `R` such that `a * b = 0`, then `a`
> and `b` are both called zero divisors.

The reusable source-facing owner is the predicate `Ch7.IsZeroDivisor a` introduced with this project
vocabulary (a non-zero element admitting a non-zero annihilator); it is stated in its own module
`Ch7.Remark_7_2_1` and reused here rather than redeclared. This item is the defining item, so the
numbered companion lemmas below bridge that predicate to mathlib's canonical owner, the submonoid
`nonZeroDivisors R` (`a ∉ nonZeroDivisors R`), and expose the source's left/right symmetry.

The "Let `R` be a ring" scope of the source is captured in the companions via `[Ring R]` over the
element-level predicate, which itself remains available under the faithful
minimal fragment `[Mul R] [Zero R]`. All bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- Definition 7.2.1 (1). The canonical mathlib bridge for zero divisors: an element `a` of a
ring `R` fails to lie in the submonoid `nonZeroDivisors R` exactly when `IsRegular a` fails, i.e.
when some non-zero `b` satisfies `a * b = 0` or `b * a = 0`. This is the ring-level form of
mathlib's `isRegular_iff_mem_nonZeroDivisors`, whose canonical statement lives in the
`MonoidWithZero`/`GroupWithZero` section on `nonZeroDivisors`. The existential witness stays
internal; consumers use this `_iff` rather than inspecting it. -/
theorem definition_7_2_1_isZeroDivisor_iff {R : Type u} [Ring R] (a : R) :
    IsZeroDivisor a ↔ a ≠ 0 ∧ a ∉ nonZeroDivisors R :=
  sorry

/-- Definition 7.2.1 (2). The annihilator companion of the source definition: an element `a` of a
ring is a zero divisor iff some non-zero `b` satisfies `a * b = 0` or `b * a = 0`. This is the
definitional specification of `Ch7.IsZeroDivisor`, matching the source's symmetric wording that if
`a * b = 0` with `a`, `b ≠ 0` then `a` and `b` are both called zero divisors. -/
theorem definition_7_2_1_isZeroDivisor_annihilator {R : Type u} [Ring R] (a : R) :
    IsZeroDivisor a ↔ a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ (a * b = 0 ∨ b * a = 0) :=
  Iff.rfl

/-- Definition 7.2.1 (3). Boundary companion for the source's "non-zero elements" side condition:
zero is never a zero divisor, in any `R` merely carrying `Mul` and `Zero`. -/
theorem definition_7_2_1_zero_not_isZeroDivisor {R : Type u} [Mul R] [Zero R] :
    ¬ IsZeroDivisor (0 : R) :=
  fun h ↦ h.1 rfl

/-- Definition 7.2.1 (4). The source's main claim: if `a` and `b` are non-zero elements of a ring
`R` with `a * b = 0`, then `a` is a zero divisor. This is the left-factor half of "`a` and `b` are
both called zero divisors", via the annihilator witness `b`. -/
theorem definition_7_2_1_mul_eq_zero_left_isZeroDivisor {R : Type u} [Ring R] (a b : R)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) : IsZeroDivisor a :=
  sorry

/-- Definition 7.2.1 (5). The source's main claim: if `a` and `b` are non-zero elements of a ring
`R` with `a * b = 0`, then `b` is a zero divisor. This is the right-factor half of "`a` and `b`
are both called zero divisors", via the annihilator witness `a`. -/
theorem definition_7_2_1_mul_eq_zero_right_isZeroDivisor {R : Type u} [Ring R] (a b : R)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) : IsZeroDivisor b :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Definition 7.2.1 and the source-facing bridge companions.
#check @nonZeroDivisors
#check @mem_nonZeroDivisors_iff
#check @notMem_nonZeroDivisors_iff
#check @isRegular_iff_mem_nonZeroDivisors
#check @Ch7.IsZeroDivisor
#check @Ch7.definition_7_2_1_isZeroDivisor_iff
#check @Ch7.definition_7_2_1_isZeroDivisor_annihilator
#check @Ch7.definition_7_2_1_zero_not_isZeroDivisor
#check @Ch7.definition_7_2_1_mul_eq_zero_left_isZeroDivisor
#check @Ch7.definition_7_2_1_mul_eq_zero_right_isZeroDivisor
