/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.NonZeroDivisors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_2_1

/-!
# Exercise 7.2.1: products of zero divisors

Shoup, §7.1.2, printed as Exercise 7.3 (carried under this item's label `Exercise 7.2.1`): let `R`
be a ring and `a, b ∈ R` with `a * b ≠ 0`. Then `a * b` is a zero divisor if and only if `a` is a
zero divisor or `b` is a zero divisor.

The source's zero divisor vocabulary is the project predicate `Ch7.IsZeroDivisor` (a non-zero
element admitting a non-zero annihilator on either side), bridged to mathlib's canonical submonoid
`nonZeroDivisors R` by `Ch7.definition_7_2_1_isZeroDivisor_iff`. The multiplicative content is
mathlib's `mul_mem_nonZeroDivisors`: a product lies in `nonZeroDivisors` exactly when both factors
do. The source's "ring" is the project's commutative ring with unity, `[CommRing R]`. All bodies are
`:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- Exercise 7.2.1 (Shoup, printed Exercise 7.3). Let `R` be a ring and `a, b ∈ R` with
`a * b ≠ 0`. Then `a * b` is a zero divisor if and only if `a` is a zero divisor or `b` is a zero
divisor. The hypothesis `a * b ≠ 0` is the source's side condition on the element under study; it
is expressly *not* a restriction on which statement is intended. -/
theorem exercise_7_2_1_mul_isZeroDivisor_iff {R : Type u} [CommRing R] (a b : R)
    (hab : a * b ≠ 0) : IsZeroDivisor (a * b) ↔ IsZeroDivisor a ∨ IsZeroDivisor b :=
  sorry

/-- Canonical form of Exercise 7.2.1 through mathlib's `nonZeroDivisors` submonoid: under the
source hypotheses (in particular `a * b ≠ 0`), the product `a * b` is *not* a non-zero divisor
exactly when one of the factors is not. This is the product half of
`nonZeroDivisors R` being a submonoid, `mul_mem_nonZeroDivisors`, rewritten through
`Ch7.definition_7_2_1_isZeroDivisor_iff`. -/
theorem exercise_7_2_1_mul_notMem_nonZeroDivisors_iff {R : Type u} [CommRing R] (a b : R)
    (hab : a * b ≠ 0) :
    (a * b ∉ nonZeroDivisors R) ↔ a ∉ nonZeroDivisors R ∨ b ∉ nonZeroDivisors R :=
  sorry

end Ch7

end

-- Canonical mathlib owners and source-facing bridge declarations for Exercise 7.2.1.
#check @nonZeroDivisors
#check @mul_mem_nonZeroDivisors
#check @Ch7.IsZeroDivisor
#check @Ch7.definition_7_2_1_isZeroDivisor_iff
#check @Ch7.exercise_7_2_1_mul_isZeroDivisor_iff
#check @Ch7.exercise_7_2_1_mul_notMem_nonZeroDivisors_iff
