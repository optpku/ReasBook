/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Witness
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_CyclicField
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_CyclicTest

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

set_option maxHeartbeats 2000000 in
/-- Choose a positive norm-class representative of valuation s. Adjoin
the unramified extension of degree s [E:F]. The fixed field of the action
of that representative has the required uniformizer and unramified layer. -/
lemma existence [CharZero F] (E : 𝓘) [FiniteDimensional F E] [IsAbelianGalois F E]
    (a : Fˣ) : ∃ σ : Gal(E/F), IsFiniteArithmeticReciprocity E a σ := by
  obtain ⟨vE,tE,locE,extE⟩ := NFArtin.extend F E
  obtain ⟨b,s,hs,hb,hn⟩ := positive (E := E) a
  obtain ⟨U,dU,gU,vU,tU,locU,hu,hd⟩ := test_layer F Ω (finrank F E * s)
    (Nat.mul_pos finrank_pos hs)
  let L := E ⊔ U
  letI : IsAbelianGalois F L := abelian_sup E U
  let j : U →ₐ[F] L := IntermediateField.inclusion le_sup_right
  obtain ⟨vL,tL,locL,extL⟩ := NFArtin.extend F L
  obtain ⟨ρ,_,_,hr⟩ := NFNormOrder.all_kernels F L
  obtain ⟨hsep,hval⟩ := cyclic_test E U hu b s hs hb hd (ρ := ρ) hr
  obtain ⟨M,hm,dM,hker,hunr⟩ := cyclic_field L U hu j (ρ := ρ) hr
    (Subgroup.zpowers (ρ b)) hsep
  obtain ⟨vM,tM,locM,extM⟩ := NFArtin.extend F M
  have hnorm : b ∈ Algebra.normGroup F M := (hker b).mpr (Subgroup.mem_zpowers _)
  obtain ⟨π,hπ,he⟩ := preimage_uniformizer b s hs hb hnorm fun x hx =>
    hval x ((hker x).mp hx)
  exact witness E L M le_sup_left hm a π hπ (by rw [he]; exact hn) (hunr vM tM locM)

end LocalField.NFArithmetic
