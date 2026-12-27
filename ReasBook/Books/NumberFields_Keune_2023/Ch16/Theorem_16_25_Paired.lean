/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_CompareAction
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
variable (E U L M : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsAbelianGalois F E]
    [FiniteDimensional F U] [IsAbelianGalois F U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U] [FiniteDimensional F L] [IsAbelianGalois F L]
    [FiniteDimensional F M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
local notation "T" => (E ⊔ M : IntermediateField F (AlgebraicClosure F))
local notation "D" => (L ⊔ M : IntermediateField F (AlgebraicClosure F))
local notation "iE" => (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ M))
local notation "iM" => (IntermediateField.inclusion (le_sup_right : M ≤ E ⊔ M))
local notation "jL" => (IntermediateField.inclusion (le_sup_left : L ≤ L ⊔ M))
local notation "jM" => (IntermediateField.inclusion (le_sup_right : M ≤ L ⊔ M))

variable [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation M)]

set_option maxHeartbeats 2000000 in
/-- The same residue power controls both restrictions.  On the test layer
the exponent is multiplied by the residue degree of the auxiliary field. -/
lemma paired [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    (he : E ≤ L) (hu : U ≤ L) (σ : Gal(E/F)) (τ : Gal(L/F))
    (φ : Gal(U/F)) (hφ : IsFrobenius F U φ) :
    letI : Algebra M T := (iM).toRingHom.toAlgebra
    letI : Algebra M D := (jM).toRingHom.toAlgebra
    ∀ (ψ : Gal(T/M)) (δ : Gal(D/M)), IsFrobenius M T ψ →
      (∀ x, iE (σ x) = ψ (iE x)) → (∀ y, jL (τ y) = δ (jL y)) →
      ∃ k : ℕ, restrictAlong (IntermediateField.inclusion he) τ = σ ^ k ∧
        restrictAlong (IntermediateField.inclusion hu) τ = φ ^ (finrank κ[F] κ[M] * k) := by
  letI : Algebra M T := (iM).toRingHom.toAlgebra
  letI : Algebra M D := (jM).toRingHom.toAlgebra
  intro ψ δ hψ hσ hτ
  let j : T →ₐ[F] D := IntermediateField.inclusion (sup_le_sup he le_rfl)
  let e : E →ₐ[F] L := IntermediateField.inclusion he
  let u : U →ₐ[F] L := IntermediateField.inclusion hu
  let b := (jL).comp u
  letI : Algebra T D := j.toRingHom.toAlgebra
  letI : Algebra U D := b.toRingHom.toAlgebra
  letI : IsScalarTower F M D := .of_algebraMap_eq' (jM).comp_algebraMap.symm
  letI : IsScalarTower F M T := .of_algebraMap_eq' (iM).comp_algebraMap.symm
  letI : IsScalarTower F T D := .of_algebraMap_eq' j.comp_algebraMap.symm
  letI : IsScalarTower M T D := .of_algebraMap_eq' rfl
  letI : IsScalarTower F U D := .of_algebraMap_eq' b.comp_algebraMap.symm
  letI : FiniteDimensional M D := .right F M D
  letI : FiniteDimensional M T := .right F M T
  letI : FiniteDimensional T D := .right F T D
  letI : FiniteDimensional U D := .right F U D
  letI : IsGalois M T := galois_join E M
  obtain ⟨v,t,loc,hv⟩ := NFArtin.extend M D
  letI : (v₀ M).HasExtension (v₀ T) := automatic
  letI : (v₀ T).HasExtension (v₀ D) := automatic
  letI : (v₀ F).HasExtension (v₀ U) := automatic
  letI : (v₀ U).HasExtension (v₀ D) := automatic
  obtain ⟨k,hk⟩ := power_on_residue δ
  refine ⟨k,?_,?_⟩
  · apply compare_action (F := M) (E := T) (L := D) iE (iE).injective
      σ _ ψ hψ δ hσ _ hk
    intro x
    exact (congrArg jL (restrictAlong_commutes e τ x)).trans (hτ (e x))
  · apply frobenius_power hφ
    rw [pow_mul, ← residue_card (E := M)]
    apply descend_power (δ := δ) _ hk
    intro x
    exact (congrArg jL (restrictAlong_commutes u τ x)).trans (hτ (u x))

end LocalField.NFArithmetic
