/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Prescription
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_DescendAction
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_NormDegree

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
local notation "𝓘" => IntermediateField F Ω

set_option maxHeartbeats 2000000 in
lemma unramified_value [CharZero F] (E : 𝓘) [FiniteDimensional F E] [IsAbelianGalois F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {a : Fˣ} {σ φ : Gal(E/F)} (hφ : IsFrobenius F E φ)
    (hσ : IsFiniteArithmeticReciprocity E a σ) : σ = φ ^ valuation F a := by
  obtain ⟨M,hM,vM,tM,locM,vT,tT,locT,π,δ,_,_,_,_,hπ,hδ,hn,hc⟩ := hσ
  let T := E ⊔ M
  let iM : M →ₐ[F] T := IntermediateField.inclusion le_sup_right
  let iE : E →ₐ[F] T := IntermediateField.inclusion le_sup_left
  letI : Algebra M T := iM.toRingHom.toAlgebra
  letI : Algebra E T := iE.toRingHom.toAlgebra
  letI : IsScalarTower F M T := .of_algebraMap_eq' iM.comp_algebraMap.symm
  letI : IsScalarTower F E T := .of_algebraMap_eq' iE.comp_algebraMap.symm
  letI : FiniteDimensional M T := .right F M T
  letI : FiniteDimensional E T := .right F E T
  letI : (v₀ F).HasExtension (v₀ M) := automatic
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  letI : (v₀ E).HasExtension (v₀ T) := automatic
  letI : (v₀ M).HasExtension (v₀ T) := automatic
  have hs : σ = φ ^ finrank κ[F] κ[M] := by
    apply frobenius_power hφ
    rw [← residue_card]
    exact descend_power (σ := σ) (δ := δ) hc hδ.residueField_apply
  apply Eq.trans hs
  rw [← zpow_natCast, ← orderOf_dvd_sub_iff_zpow_eq_zpow,frobenius_order hφ]
  have hd := (norm_iff_dvd hφ.isUnramified _).mp hn
  rw [val_div,norm_separable,hπ,mul_one] at hd
  exact dvd_sub_comm.mp hd

end LocalField.NFArithmetic
