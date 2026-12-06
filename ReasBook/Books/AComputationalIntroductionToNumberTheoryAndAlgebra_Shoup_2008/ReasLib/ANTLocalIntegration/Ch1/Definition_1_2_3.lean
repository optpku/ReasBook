/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_1
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Definition 1.2.3: the sum of two ideals of `ℤ`

The source defines, for ideals `I₁` and `I₂` of `ℤ`, the set
`I₁ + I₂ = {a₁ + a₂ : a₁ ∈ I₁, a₂ ∈ I₂}` and observes that it is again an ideal, checking
closure under addition and under multiplication by an integer.

The canonical bundled owner of this operation is mathlib's `Ideal.add` (equivalently `⊔`); the
source's set-valued presentation is recovered by the coercion `Ideal ℤ → Set ℤ`, and the
source's notion of ideal of `ℤ` is the predicate `Int.IsIdeal` of Definition 1.2.1.
-/

public section

namespace Int

/-- Definition 1.2.3 (1): the underlying set of the bundled sum `I₁ + I₂` is exactly the source's
set `{a₁ + a₂ : a₁ ∈ I₁, a₂ ∈ I₂}`. -/
theorem coe_add_eq_setOf_exists_add (I₁ I₂ : Ideal ℤ) :
    ((I₁ + I₂ : Ideal ℤ) : Set ℤ) = {x : ℤ | ∃ a₁ ∈ I₁, ∃ a₂ ∈ I₂, a₁ + a₂ = x} :=
  sorry

/-- Definition 1.2.3 (2): the sum `I₁ + I₂` is again an ideal of `ℤ` in the set-theoretic sense of
Definition 1.2.1. -/
theorem isIdeal_add (I₁ I₂ : Ideal ℤ) : IsIdeal ((I₁ + I₂ : Ideal ℤ) : Set ℤ) :=
  sorry

/-- Definition 1.2.3 (3): addition closure of the ideal `I₁ + I₂`. If `a₁ + a₂` and `b₁ + b₂` lie
in the sum, then `(a₁ + a₂) + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂)` lies in the sum. -/
theorem add_mem_of_mem_add {I₁ I₂ : Ideal ℤ} {a₁ a₂ b₁ b₂ : ℤ}
    (ha₁ : a₁ ∈ I₁) (ha₂ : a₂ ∈ I₂) (hb₁ : b₁ ∈ I₁) (hb₂ : b₂ ∈ I₂) :
    (a₁ + a₂) + (b₁ + b₂) ∈ ((I₁ + I₂ : Ideal ℤ) : Set ℤ) :=
  sorry

/-- Definition 1.2.3 (4): multiplication closure of the ideal `I₁ + I₂`. If `a₁ + a₂` lies in the
sum and `z : ℤ`, then `(a₁ + a₂) * z = a₁ * z + a₂ * z` lies in the sum. -/
theorem mul_mem_of_mem_add {I₁ I₂ : Ideal ℤ} {a₁ a₂ : ℤ}
    (ha₁ : a₁ ∈ I₁) (ha₂ : a₂ ∈ I₂) (z : ℤ) :
    (a₁ + a₂) * z ∈ ((I₁ + I₂ : Ideal ℤ) : Set ℤ) :=
  sorry

end Int

-- Canonical reuse: the bundled ideal sum, its supremum form, and the closure laws underlying the
-- source's verification.
#check Ideal.add_eq_sup
#check Ideal.add_mem
#check Ideal.mul_mem_right
#check Submodule.mem_sup

end
