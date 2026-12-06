/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_4_15

/-!
# Example 7.6.13: reduction `ℤ_{n₂} ⟶ ℤ_{n₁}` is a surjective ring homomorphism

Extending Example 6.4.15, if `n₁` and `n₂` are positive integers with `n₁ ∣ n₂`, the map
`ρ̄ : ℤ_{n₂} ⟶ ℤ_{n₁}` sending `[a]_{n₂}` to `[a]_{n₁}` is a surjective ring homomorphism.

Translation. This map is mathlib's canonical `ZMod.castHom h (ZMod n₁)`, whose value formula is
`ZMod.cast`. The source's positivity hypothesis is a setup condition inherited from Example 6.4.15;
the statement holds for all `n₁ ∣ n₂`, so it is stated at that generality.
-/

public section

namespace Ch7

/-- Example 7.6.13: the reduction map `ρ̄ : ℤ_{n₂} ⟶ ℤ_{n₁}`, `[a]_{n₂} ↦ [a]_{n₁}`,
for `n₁ ∣ n₂`, as the canonical ring homomorphism `ZMod.castHom h (ZMod n₁)`. -/
abbrev example_7_6_13_reductionRingHom (n₁ n₂ : ℕ) (h : n₁ ∣ n₂) :
    ZMod n₂ →+* ZMod n₁ :=
  ZMod.castHom h (ZMod n₁)

/-- Example 7.6.13 (1): the reduction map sends `[a]_{n₂}` to `[a]_{n₁}`, i.e. to `ZMod.cast a`. -/
theorem example_7_6_13_reductionRingHom_apply (n₁ n₂ : ℕ) (h : n₁ ∣ n₂) (a : ZMod n₂) :
    example_7_6_13_reductionRingHom n₁ n₂ h a = ZMod.cast a :=
  sorry

/-- Example 7.6.13 (2): the reduction map `ρ̄ : ℤ_{n₂} ⟶ ℤ_{n₁}` is surjective. -/
theorem example_7_6_13_reductionRingHom_surjective (n₁ n₂ : ℕ) (h : n₁ ∣ n₂) :
    Function.Surjective (example_7_6_13_reductionRingHom n₁ n₂ h) :=
  sorry

end Ch7
