/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_ResiduePowers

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
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]

variable {M : Type*} {L : Type*} [Field M] [Field L] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra M L] [FiniteDimensional M L]
    [(v₀ M).HasExtension (v₀ L)] [Algebra E L] [(v₀ E).HasExtension (v₀ L)]

set_option maxHeartbeats 2000000 in
/-- A commutative square of field maps induces one on the residue fields,
even if the two automorphisms are regarded over different base fields. -/
lemma reduce_commutes {σ : Gal(E/F)} {δ : Gal(L/M)}
    (hc : ∀ a : E, algebraMap E L (σ a) = δ (algebraMap E L a))
    (x : κ[E]) :
    algebraMap κ[E] κ[L] (reduceHom σ x) = reduceHom δ (algebraMap κ[E] κ[L] x) := by
  obtain ⟨a,rfl⟩ := residue_surjective x
  let b : 𝒪[E] := ⟨σ a, NFArtin.preserves_integer σ a.property⟩
  let c := algebraMap 𝒪[E] 𝒪[L] a
  let d : 𝒪[L] := ⟨δ c, NFArtin.preserves_integer δ c.property⟩
  change residue 𝒪[L] (algebraMap 𝒪[E] 𝒪[L] b) = residue 𝒪[L] d
  exact congrArg (residue 𝒪[L]) (Subtype.ext (hc a))

lemma descend_power {σ : Gal(E/F)} {δ : Gal(L/M)}
    (hc : ∀ a : E, algebraMap E L (σ a) = δ (algebraMap E L a))
    {n : ℕ} (h : ∀ x : κ[L], reduceHom δ x = x ^ n) (x : κ[E]) :
    reduceHom σ x = x ^ n := by
  apply (algebraMap κ[E] κ[L]).injective
  rw [reduce_commutes hc,h,map_pow]

end LocalField.NFArithmetic
