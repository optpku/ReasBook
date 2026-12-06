/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Remark_7_2_1

/-!
# Example 7.2.12: zero divisors in a product of two non-trivial rings

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 189.




No new owner is introduced. In the source's §7.1.2 vocabulary a zero divisor of a ring `R` is
mathlib's `a ∉ nonZeroDivisors R` (a non-zero element admitting a non-zero annihilator); the
product ring `R₁ × R₂` is mathlib's `Prod` carrier with `Prod.instRing`; and the non-domain
conclusion is mathlib's `false_of_nontrivial_of_product_domain`. The bridge lemmas below re-expose
these shipped owners in the source's own phrasing. The disjunct `(a₁ = 0) ↔ (a₂ = 0)` is the
formal reading of "exactly one of `a₁` or `a₂` is zero" that is faithful when read together with
the preceding disjuncts `a₁ ∉ nonZeroDivisors R₁` and `a₂ ∉ nonZeroDivisors R₂`.
-/

public section

namespace Ch7

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 189.



 -/
theorem example_7_2_12_isZeroDivisor_prod_iff (R₁ : Type u) (R₂ : Type v) [Ring R₁] [Nontrivial R₁]
    [Ring R₂] [Nontrivial R₂] (a₁ : R₁) (a₂ : R₂) :
    IsZeroDivisor (a₁, a₂) ↔
      IsZeroDivisor a₁ ∨ IsZeroDivisor a₂ ∨
        (a₁ = 0 ∧ a₂ ≠ 0) ∨ (a₁ ≠ 0 ∧ a₂ = 0) :=
  sorry

/-- Example 7.2.12 (2): for two non-trivial rings `R₁`, `R₂`, the product ring `R₁ × R₂` is not an
integral domain. This is the source's "in particular" clause, stated through mathlib's data-free
`IsDomain` predicate on the concrete `Prod` carrier. -/
theorem example_7_2_12_not_isDomain (R₁ : Type u) (R₂ : Type v) [Ring R₁] [Nontrivial R₁]
    [Ring R₂] [Nontrivial R₂] : ¬ IsDomain (R₁ × R₂) :=
  sorry

/-- Example 7.2.12 (3): the annihilator form of the zero-divisor characterization for
`R₁ × R₂`, exposing the source's "product-zero" reading through mathlib's
`notMem_nonZeroDivisors_iff` shape: `(a₁, a₂)` is a zero divisor with a non-zero witness `y` such
that `(a₁, a₂) * y = 0` (equivalently `y * (a₁, a₂) = 0`). This lets downstream proofs transfer the
characterization to a raw annihilator witness. -/
theorem example_7_2_12_isZeroDivisor_prod_iff_exists (R₁ : Type u) (R₂ : Type v) [Ring R₁]
    [Nontrivial R₁] [Ring R₂] [Nontrivial R₂] (a₁ : R₁) (a₂ : R₂) :
    (a₁, a₂) ∉ nonZeroDivisors (R₁ × R₂) ↔
      (∃ y : R₁ × R₂, y ≠ 0 ∧ (a₁, a₂) * y = 0) ∨
        ∃ y : R₁ × R₂, y ≠ 0 ∧ y * (a₁, a₂) = 0 :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Example 7.2.12, plus the source-facing bridge lemmas.
#check @nonZeroDivisors
#check @mem_nonZeroDivisors_iff
#check @notMem_nonZeroDivisors_iff
#check @false_of_nontrivial_of_product_domain
#check @isDomain_iff_noZeroDivisors_and_nontrivial
#check @Ch7.example_7_2_12_isZeroDivisor_prod_iff
#check @Ch7.example_7_2_12_not_isDomain
#check @Ch7.example_7_2_12_isZeroDivisor_prod_iff_exists
