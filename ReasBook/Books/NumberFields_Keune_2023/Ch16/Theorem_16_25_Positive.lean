/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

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
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]

set_option maxHeartbeats 2000000 in
/-- Multiplication by a degree-th power changes the valuation without
changing the norm class. -/
lemma positive (a : Fˣ) : ∃ (b : Fˣ) (s : ℕ), 0 < s ∧
    valuation F b = (s : ℤ) ∧ a / b ∈ Algebra.normGroup F E := by
  obtain ⟨π,hπ⟩ := uniformizer F
  let t : ℤ := max 1 (1 - valuation F a)
  let c := (π ^ t) ^ finrank F E
  let b := a * c
  have h : 0 < valuation F b := by
    have ht : (0 : ℤ) ≤ t := le_trans zero_le_one (le_max_left _ _)
    have hn : (1 : ℤ) ≤ finrank F E := by
      exact_mod_cast (finrank_pos (R := F) (M := E))
    have hle := mul_le_mul_of_nonneg_right hn ht
    rw [one_mul] at hle
    have hb : 1 - valuation F a ≤ t := le_max_right _ _
    change 0 < valuation F (a * (π ^ t) ^ finrank F E)
    rw [valuation_mul,← zpow_natCast,valuation_zpow,valuation_zpow,hπ,mul_one]
    omega
  refine ⟨b,(valuation F b).toNat,by omega,by omega,?_⟩
  rw [show a / b = c⁻¹ by simp [b]]
  exact (Algebra.normGroup F E).inv_mem (NFUnitNorm.norm_pow _)

set_option maxHeartbeats 2000000 in
/-- The least positive valuation of norms forces a preimage of valuation one. -/
lemma preimage_uniformizer [Algebra.IsSeparable F E] (b : Fˣ) (s : ℕ)
    (hs : 0 < s) (hb : valuation F b = (s : ℤ)) (hn : b ∈ Algebra.normGroup F E)
    (hd : ∀ x ∈ Algebra.normGroup F E, (s : ℤ) ∣ valuation F x) :
    ∃ π : Eˣ, valuation E π = 1 ∧ 𝓝[F,E] π = b := by
  letI : Finite κ[F] := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite κ[E] := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  obtain ⟨y,rfl⟩ := hn
  obtain ⟨π,hπ⟩ := uniformizer E
  have h₁ := hd (𝓝[F,E] π) ⟨π,rfl⟩
  rw [norm_separable,hπ,mul_one] at h₁
  rw [norm_separable] at hb
  have h₂ : (finrank κ[F] κ[E] : ℤ) ∣ (s : ℤ) := ⟨_,hb.symm⟩
  have hf : finrank κ[F] κ[E] = s :=
    Nat.dvd_antisymm (Int.ofNat_dvd.mp h₂) (Int.ofNat_dvd.mp h₁)
  rw [hf] at hb
  refine ⟨y,?_,rfl⟩
  exact mul_left_cancel₀ (by exact_mod_cast hs.ne' : (s : ℤ) ≠ 0) (hb.trans (mul_one _).symm)

end LocalField.NFArithmetic
