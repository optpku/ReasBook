/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_DescendAction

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
variable {A : Type v} {B : Type w} [Field A] [Field B] [Algebra F A] [Algebra F B]
    [FiniteDimensional F A] [FiniteDimensional F B]
    [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
    [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]

set_option maxHeartbeats 2000000 in
lemma conjugate_power [(v₀ F).HasExtension (v₀ A)] [(v₀ F).HasExtension (v₀ B)]
    (e : A ≃ₐ[F] B) (φ : Gal(A/F)) (n : ℕ)
    (h : ∀ x : κ[A], reduceHom φ x = x ^ n) :
    ∀ y : κ[B], reduceHom (AlgEquiv.autCongr e φ) y = y ^ n := by
  letI : Algebra B A := e.symm.toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower F B A := .of_algebraMap_eq' e.symm.toAlgHom.comp_algebraMap.symm
  letI : FiniteDimensional B A := .right F B A
  letI : (v₀ B).HasExtension (v₀ A) := automatic
  apply descend_power (δ := φ) _ h
  intro b
  change e.symm (e (φ (e.symm b))) = _
  rw [e.symm_apply_apply]
  rfl

set_option maxHeartbeats 2000000 in
lemma transport_frob (e : A ≃ₐ[F] B) (φ : Gal(A/F))
    (h : IsFrobenius F A φ) : IsFrobenius F B (AlgEquiv.autCongr e φ) := by
  letI : (v₀ F).HasExtension (v₀ A) := automatic
  letI : (v₀ F).HasExtension (v₀ B) := automatic
  refine ⟨?_,stabilizes _,conjugate_power e φ q[F] h.residueField_apply⟩
  rw [isUnramified_def,← reduce_ker]
  apply bot_unique
  intro δ hδ
  have hδ' : reduceHom δ = 1 := MonoidHom.mem_ker.mp hδ
  have hc := conjugate_power e.symm δ 1 (fun x => by rw [hδ',pow_one]; rfl)
  have hi := (MonoidHom.ker_eq_bot_iff (reduceHom (F := F) (E := A))).mp
    (reduce_ker.trans h.isUnramified)
  apply Subgroup.mem_bot.mpr
  apply (AlgEquiv.autCongr e.symm).injective
  apply hi
  rw [map_one,map_one]
  exact AlgEquiv.ext fun x => (hc x).trans (pow_one x)

end LocalField.NFArithmetic
