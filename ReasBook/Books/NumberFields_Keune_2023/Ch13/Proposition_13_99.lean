/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_99_Density
public import NumberFields_Keune_2023.Ch13.Proposition_13_99_PrimeValue
public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity

/-! # Proposition 13.42 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

theorem exists_hasDirichletDensity_trivialPrimes {𝔪 : Modulus K}
    (X : Subgroup (DirichletChar K 𝔪)) [Finite X] :
    ∃ δ : ℝ, HasDirichletDensity K (trivialPrimes X) δ := by
  obtain ⟨δ,h,_⟩ := NFDensity.result 𝔪 X
  exact ⟨δ,h⟩

theorem hasDirichletDensity_le_inv_card_trivialPrimes {𝔪 : Modulus K}
    (X : Subgroup (DirichletChar K 𝔪)) [Finite X] {δ : ℝ}
    (hδ : HasDirichletDensity K (trivialPrimes X) δ) :
    δ ≤ (Nat.card X : ℝ)⁻¹ := by
  obtain ⟨d,h,hd⟩ := NFDensity.result 𝔪 X
  exact (tendsto_nhds_unique hδ h).symm ▸ hd

end Modulus

end NumberField
