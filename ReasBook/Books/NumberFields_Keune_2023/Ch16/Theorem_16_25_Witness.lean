/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Prescription
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_SubUnramified
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_LocalEmbedding
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Join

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
variable (E L M : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [FiniteDimensional F L] [IsAbelianGalois F L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [FiniteDimensional F M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]

set_option maxHeartbeats 2000000 in
/-- An unramified overfield over M suffices. Only its subfield E M is
needed in the finite-layer prescription. -/
lemma witness (he : E ≤ L) (hm : M ≤ L) (a : Fˣ) (π : Mˣ) (hπ : valuation M π = 1)
    (hn : a / 𝓝[F,M] π ∈ Algebra.normGroup F E) :
    letI : Algebra M L := (IntermediateField.inclusion hm).toRingHom.toAlgebra
    IsUnramified M L → ∃ σ : Gal(E/F), IsFiniteArithmeticReciprocity E a σ := by
  let T := E ⊔ M
  let iM : M →ₐ[F] T := IntermediateField.inclusion le_sup_right
  let iE : E →ₐ[F] T := IntermediateField.inclusion le_sup_left
  let j : T →ₐ[F] L := IntermediateField.inclusion (sup_le he hm)
  letI : Algebra M L := (IntermediateField.inclusion hm).toRingHom.toAlgebra
  letI : Algebra M T := iM.toRingHom.toAlgebra
  letI : Algebra T L := j.toRingHom.toAlgebra
  letI : IsScalarTower F M T := .of_algebraMap_eq' iM.comp_algebraMap.symm
  letI : IsScalarTower F M L := .of_algebraMap_eq' (IntermediateField.inclusion hm).comp_algebraMap.symm
  letI : IsScalarTower F T L := .of_algebraMap_eq' j.comp_algebraMap.symm
  letI : IsScalarTower M T L := .of_algebraMap_eq' rfl
  letI : FiniteDimensional M L := .right F M L
  letI : FiniteDimensional M T := .right F M T
  letI : FiniteDimensional T L := .right F T L
  letI : IsGalois M T := galois_join E M
  letI : IsGalois M L := IsGalois.tower_top_of_isGalois F M L
  obtain ⟨vT,tT,locT,extT⟩ := NFArtin.extend M T
  letI : (v₀ F).HasExtension (v₀ M) := automatic
  letI : (v₀ M).HasExtension (v₀ L) := automatic
  letI : (v₀ T).HasExtension (v₀ L) := automatic
  intro hu
  obtain ⟨φ,hφ⟩ := frob_exists (unramified_sub (E := T) hu)
  let σ := restrictAlong iE (φ.restrictScalars F)
  exact ⟨σ,M,inferInstance,inferInstance,inferInstance,inferInstance,vT,tT,locT,
    π,φ,continuous_map (F := F) (E := M),continuous_map (F := M) (E := T),
    compare_map (F := F) (E := M),compare_map (F := M) (E := T),
    hπ,hφ,hn,restrictAlong_commutes iE (φ.restrictScalars F)⟩

end LocalField.NFArithmetic
