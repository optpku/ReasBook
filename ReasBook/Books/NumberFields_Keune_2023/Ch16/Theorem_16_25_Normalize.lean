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

lemma normalize_unramified [IsGalois F E] (h : IsUnramified F E) (ρ : Fˣ →* Gal(E/F))
    (hs : Function.Surjective ρ) (hk : ∀ x, ρ x = 1 ↔ x ∈ Algebra.normGroup F E)
    (φ : Gal(E/F)) : ∃ r : ℤ, ∀ x, (ρ x) ^ r = φ ^ valuation F x := by
  obtain ⟨y,rfl⟩ := hs φ
  refine ⟨valuation F y,fun x => ?_⟩
  rw [← map_zpow,← map_zpow,← div_eq_one,← map_div,hk,norm_iff_dvd h,val_div,
    valuation_zpow,valuation_zpow,mul_comm,sub_self]
  exact dvd_zero _

set_option maxHeartbeats 2000000 in
/-- A finite layer of degree divisible by the given residue degree times
the target degree distinguishes the two exponents on the target. -/
lemma detect {G : Type*} [Group G] [Finite G] {H : Type*} [Group H]
    (σ : G) (φ : H) {f k : ℕ} {r : ℤ} (hf : 0 < f)
    (hd : Nat.card G * f ∣ orderOf φ)
    (he : (φ ^ (f * k)) ^ r = φ ^ (f : ℤ)) : (σ ^ k) ^ r = σ := by
  have ha : ((Nat.card G * f : ℕ) : ℤ) ∣ ((f * k : ℕ) : ℤ) * r - (f : ℤ) := by
    apply dvd_trans (Int.ofNat_dvd.mpr hd)
    rw [orderOf_dvd_sub_iff_zpow_eq_zpow,zpow_mul,zpow_natCast]
    exact he
  have hb : (Nat.card G : ℤ) ∣ (k : ℤ) * r - 1 := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_comm (Nat.card G : ℤ),mul_assoc,← mul_sub_one] at ha
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hf.ne' : (f : ℤ) ≠ 0)).mp ha
  have hc : (orderOf σ : ℤ) ∣ (k : ℤ) * r - 1 :=
    dvd_trans (Int.ofNat_dvd.mpr (orderOf_dvd_natCard σ)) hb
  rw [orderOf_dvd_sub_iff_zpow_eq_zpow,zpow_mul,zpow_natCast,zpow_one] at hc
  exact hc

end LocalField.NFArithmetic
