/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Value
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_InvertPower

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
open scoped IsMulCommutative
variable [CharZero F] (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsAbelianGalois F E]

set_option maxHeartbeats 2000000 in
/-- Use one homomorphism to compute any finite collection of values on E
and its subfields. Take d divisible by their determining degrees. -/
lemma simultaneous (d : ℕ) (hd : 0 < d) :
    ∃ θ : Fˣ →* Gal(E/F), Function.Surjective θ ∧
      (∀ x, θ x = 1 ↔ x ∈ Algebra.normGroup F E) ∧
      (∀ x e, e ∣ d → DeterminedAt E x (value E x) e → θ x = value E x) ∧
      ∀ (K : 𝓘) [FiniteDimensional F K] [IsAbelianGalois F K] (h : K ≤ E)
        (x : Fˣ) (e : ℕ), e ∣ d → DeterminedAt K x (value K x) e →
        restrictAlong (IntermediateField.inclusion h) (θ x) = value K x := by
  obtain ⟨U,dU,gU,vU,tU,locU,hu,hn⟩ := test_layer F Ω (finrank F E * d) (Nat.mul_pos finrank_pos hd)
  let L := E ⊔ U
  letI : IsAbelianGalois F L := abelian_sup E U
  letI : (v₀ F).HasExtension (v₀ U) := automatic
  let i : E →ₐ[F] L := IntermediateField.inclusion le_sup_left
  let j : U →ₐ[F] L := IntermediateField.inclusion le_sup_right
  obtain ⟨φ,hφ,_⟩ := IsFrobenius.existsUnique hu
  obtain ⟨ρ,hs,_,hr⟩ := NFNormOrder.all_kernels F L
  obtain ⟨r,hr'⟩ := normalize_unramified hu ((restrictAlong j).comp ρ)
    ((restrict_surjective j).comp hs) (fixes_iff hr j) φ
  obtain ⟨π,hπ⟩ := uniformizer F
  have hπ' := hr' π
  rw [hπ,zpow_one] at hπ'
  have hi : Function.Bijective (fun τ : Gal(E/F) => τ ^ r) :=
    invert_power (by rw [IsGalois.card_aut_eq_finrank,hn]; exact dvd_mul_right _ _) hφ _ r hπ'
  let θ : Fˣ →* Gal(E/F) := (zpowGroupHom r).comp ((restrictAlong i).comp ρ)
  have hdu : d ∣ finrank F U := by rw [hn]; exact dvd_mul_left d _
  refine ⟨θ,hi.surjective.comp ((restrict_surjective i).comp hs),?_,?_,?_⟩
  · intro x
    change (restrictAlong i (ρ x)) ^ r = 1 ↔ _
    rw [← fixes_iff hr i]
    exact ⟨fun h => hi.injective (h.trans (one_zpow r).symm),fun h => by rw [h,one_zpow]⟩
  · intro x e he hx
    exact hx U L le_sup_left le_sup_right (dvd_trans he hdu) ρ hr φ hφ r hr'
  · intro K dK gK h x e he hx
    change restrictAlong _ ((restrictAlong i (ρ x)) ^ r) = _
    rw [map_zpow,restrict_chain]
    exact hx U L (h.trans le_sup_left) le_sup_right (dvd_trans he hdu) ρ hr φ hφ r hr'

end LocalField.NFArithmetic
