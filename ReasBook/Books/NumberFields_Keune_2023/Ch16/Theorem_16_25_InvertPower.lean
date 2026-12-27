/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Normalize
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
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 2000000 in
lemma invert_power {U : Type v} [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U] [Algebra F U] [FiniteDimensional F U] [IsGalois F U]
    {G : Type*} [Group G] [Finite G] (hd : Nat.card G ∣ finrank F U)
    {φ : Gal(U/F)} (hφ : IsFrobenius F U φ) (δ : Gal(U/F)) (r : ℤ) (hr : δ ^ r = φ) :
    Function.Bijective (fun τ : G => τ ^ r) := by
  letI : (v₀ F).HasExtension (v₀ U) := automatic
  obtain ⟨k,hk⟩ := power_on_residue δ
  rw [frobenius_power hφ k hk] at hr
  have hi : Function.Surjective (fun τ : G => τ ^ r) := by
    intro σ
    refine ⟨σ ^ k,detect σ φ (f := 1) one_pos ?_ ?_⟩
    · rwa [mul_one,frobenius_order hφ]
    · simpa using hr
  exact hi.bijective_of_nat_card_le le_rfl

set_option maxHeartbeats 2000000 in
lemma restrict_chain {K E L : Type v} [Field K] [Field E] [Field L]
    [Algebra F K] [Algebra F E] [Algebra F L] [Normal F K] [Normal F E]
    (i : K →ₐ[F] E) (j : E →ₐ[F] L) (σ : Gal(L/F)) :
    restrictAlong i (restrictAlong j σ) = restrictAlong (j.comp i) σ := by
  apply AlgEquiv.ext
  intro x
  apply (j.comp i).injective
  exact ((congrArg j (restrictAlong_commutes i (restrictAlong j σ) x)).trans
    (restrictAlong_commutes j σ (i x))).trans (restrictAlong_commutes (j.comp i) σ x).symm

end LocalField.NFArithmetic
