/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_DescendAction
public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Uniformizers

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

variable {U L M : Type v} [Field U] [Field L] [Field M]
    [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra F U] [Algebra F L] [Algebra F M] [Algebra M L]
    [IsScalarTower F M L] [FiniteDimensional F L] [FiniteDimensional F U]
    [FiniteDimensional M L] [Normal F U]

set_option maxHeartbeats 2000000 in
lemma test_inertia (j : U →ₐ[F] L) (hu : IsUnramified F U)
    (hsep : ∀ δ : Gal(L/M), restrictAlong j (δ.restrictScalars F) = 1 → δ = 1) :
    IsUnramified M L := by
  letI : Algebra U L := j.toRingHom.toAlgebra
  letI : IsScalarTower F U L := .of_algebraMap_eq' j.comp_algebraMap.symm
  letI : FiniteDimensional U L := .right F U L
  letI : (v₀ M).HasExtension (v₀ L) := automatic
  letI : (v₀ U).HasExtension (v₀ L) := automatic
  letI : (v₀ F).HasExtension (v₀ U) := automatic
  rw [isUnramified_def,← reduce_ker]
  apply bot_unique
  intro δ hδ
  have h : reduceHom δ = 1 := MonoidHom.mem_ker.mp hδ
  apply Subgroup.mem_bot.mpr
  apply hsep
  have hi := (MonoidHom.ker_eq_bot_iff (reduceHom (F := F) (E := U))).mp
    (reduce_ker.trans hu)
  apply hi
  rw [map_one]
  apply AlgEquiv.ext
  intro x
  apply (algebraMap κ[U] κ[L]).injective
  have he := reduce_commutes (σ := restrictAlong j (δ.restrictScalars F)) (δ := δ)
    (restrictAlong_commutes j (δ.restrictScalars F)) x
  rw [h] at he
  exact he

end LocalField.NFArithmetic
