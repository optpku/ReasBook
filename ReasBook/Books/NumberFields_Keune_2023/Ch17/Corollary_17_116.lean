/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Corollary_17_116_Partition
public import NumberFields_Keune_2023.Ch12.Proposition_12_84_Upsilon
public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Corollary 17.52 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField

open Ideal

universe u

namespace Ideal

theorem discriminant_eq_prod_fixedField {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (p : ℕ) (hp : p.Prime)
    (hcard : Nat.card (L ≃ₐ[K] L) = p ^ 2) (hexp : ∀ g : L ≃ₐ[K] L, g ^ p = 1) :
    discriminant (𝓞 K) K L =
      ∏ H ∈ NumberField.subgroupsOfOrder (L ≃ₐ[K] L) p,
        discriminant (𝓞 K) K (IntermediateField.fixedField H) :=
  NumberField.Different.product_discriminant hp hcard hexp

end Ideal

namespace IntermediateField

theorem finrank_fixedField_eq_prime {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (p : ℕ) (hp : p.Prime)
    (hcard : Nat.card (L ≃ₐ[K] L) = p ^ 2) (hexp : ∀ g : L ≃ₐ[K] L, g ^ p = 1)
    {H : Subgroup (L ≃ₐ[K] L)} (hH : H ∈ NumberField.subgroupsOfOrder (L ≃ₐ[K] L) p) :
    Module.finrank K (fixedField H) = p := by
  have hrel : Module.finrank (fixedField H) L = p :=
    (finrank_fixedField_eq_card H).trans ((NumberField.mem_subgroupsOfOrder _ _).mp hH)
  have htot := (IsGalois.card_aut_eq_finrank K L).symm.trans hcard
  apply Nat.eq_of_mul_eq_mul_right hp.pos
  simpa only [hrel,htot,pow_two] using Module.finrank_mul_finrank K (fixedField H) L

end IntermediateField
