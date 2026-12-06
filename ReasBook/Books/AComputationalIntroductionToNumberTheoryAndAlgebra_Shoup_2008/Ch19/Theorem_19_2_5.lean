/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Proposition_19_2_3

/-!
# Theorem 19.2.5: equality of Frobenius powers and congruence of exponents

For a finite extension `E` of a finite field `F` of degree `ℓ`, the
`#F`-power Frobenius automorphism `σ` of `E` over `F` satisfies
`σ ^ i = σ ^ j` if and only if `i ≡ j` modulo `ℓ`.

This item restates Proposition 19.2.3's `FiniteField.frobenius_zpow_eq_zpow_iff_modEq`,
which is itself a thin bridge over Mathlib's canonical Frobenius owner
`FiniteField.frobeniusAlgEquivOfAlgebraic`, so the main labeled entry is a
canonical-reuse `#check` rather than a second declaration.
-/

public section

universe u v

namespace FiniteField


variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E]
  [Algebra.IsAlgebraic F E] [Finite E]

/-! Theorem 19.2.5 (numbered Theorem 19.9 in the source passage): for a finite extension
`E` of a finite field `F` with `Module.finrank F E = ℓ`, the `#F`-power Frobenius
automorphism `σ = frobeniusAlgEquivOfAlgebraic F E` satisfies `σ ^ i = σ ^ j` if and only
if `i ≡ j [ZMOD ℓ]`, for all integers `i` and `j`. -/

#check @frobenius_zpow_eq_zpow_iff_modEq

end FiniteField

end
