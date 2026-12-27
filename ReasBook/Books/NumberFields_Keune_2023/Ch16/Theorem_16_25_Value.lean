/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Existence
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Uniqueness
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_UnramifiedValue

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArithmetic
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open NFArtin
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (ValuativeRel.valuation K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (ValuativeRel.valuation K)
local notation "q[" K "]" => Nat.card κ[K]
local notation "𝓝[" K "," L "]" => Units.map (Algebra.norm K : L →* K)
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => AlgebraicClosure F
local notation "𝓘" => IntermediateField F (AlgebraicClosure F)

variable [CharZero F] (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsAbelianGalois F E]

lemma exists_unique (a : Fˣ) : ∃! σ : Gal(E/F), IsFiniteArithmeticReciprocity E a σ := by
  obtain ⟨σ,hσ⟩ := existence E a
  exact ⟨σ,hσ,fun _ hτ => unique E hτ hσ⟩

/-- The normalized value computed from any Frobenius representative. -/
def value (a : Fˣ) : Gal(E/F) := Classical.choose (exists_unique E a).exists

lemma value_spec (a : Fˣ) : IsFiniteArithmeticReciprocity E a (value E a) :=
  Classical.choose_spec (exists_unique E a).exists

lemma value_unramified [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {φ : Gal(E/F)} (hφ : IsFrobenius F E φ) (a : Fˣ) :
    value E a = φ ^ valuation F a :=
  unramified_value E hφ (value_spec E a)

lemma scale (a : Fˣ) : ∃ d : ℕ, 0 < d ∧ DeterminedAt E a (value E a) d :=
  determined E (value_spec E a)

end LocalField.NFArithmetic
