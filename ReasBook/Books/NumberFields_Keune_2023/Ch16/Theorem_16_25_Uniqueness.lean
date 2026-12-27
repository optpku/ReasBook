/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Determination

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

lemma restrict_surjective {L K : Type v} [Field L] [Field K] [Algebra F L] [Algebra F K]
    [Normal F L] [Normal F K] (i : K →ₐ[F] L) : Function.Surjective (restrictAlong i) := by
  letI : Algebra K L := i.toRingHom.toAlgebra
  letI : IsScalarTower F K L := .of_algebraMap_eq' i.comp_algebraMap.symm
  exact AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := K) (E := L)

set_option maxHeartbeats 2000000 in
lemma unique [CharZero F] (E : 𝓘) [FiniteDimensional F E] [IsAbelianGalois F E]
    {a : Fˣ} {σ τ : Gal(E/F)} (hσ : IsFiniteArithmeticReciprocity E a σ)
    (hτ : IsFiniteArithmeticReciprocity E a τ) : σ = τ := by
  obtain ⟨d,hd,h⟩ := determined E hσ
  obtain ⟨e,he,h'⟩ := determined E hτ
  obtain ⟨U,dU,gU,vU,tU,locU,hu,hn⟩ := test_layer F Ω (d*e) (Nat.mul_pos hd he)
  let L := E ⊔ U
  letI : IsAbelianGalois F L := abelian_sup E U
  letI : (v₀ F).HasExtension (v₀ U) := automatic
  let j : U →ₐ[F] L := IntermediateField.inclusion le_sup_right
  obtain ⟨φ,hφ,_⟩ := IsFrobenius.existsUnique hu
  obtain ⟨ρ,hs,_,hr⟩ := NFNormOrder.all_kernels F L
  obtain ⟨r,hr'⟩ := normalize_unramified hu ((restrictAlong j).comp ρ)
    ((restrict_surjective j).comp hs) (fixes_iff hr j) φ
  have h₁ := h U L le_sup_left le_sup_right (by rw [hn]; exact dvd_mul_right d e) ρ hr φ hφ r hr'
  have h₂ := h' U L le_sup_left le_sup_right (by rw [hn]; exact dvd_mul_left e d) ρ hr φ hφ r hr'
  exact h₁.symm.trans h₂

end LocalField.NFArithmetic
