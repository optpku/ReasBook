/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Remark_16_63_Reduction
public import NumberFields_Keune_2023.Ch16.Theorem_16_25

@[expose] public noncomputable section
universe u
open scoped WithZero
namespace LocalField.NFTame
set_option backward.isDefEq.respectTransparency false
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "v₀" => ValuativeRel.valuation
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (v₀ K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "q[" K "]" => Nat.card κ[K]
variable {ψ : (T : Type u) → [Field T] → [Algebra F T] → [FiniteDimensional F T] →
    [IsAbelianGalois F T] → Fˣ →* Gal(T/F)}

open IsLocalRing NFArtin
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsAbelianGalois F E] [(v₀ F).HasExtension (v₀ E)]

set_option maxHeartbeats 1600000 in

lemma unit_exponent (hψ : IsArtinFamily F ψ) (hn : 0 < n) (hp : (n : κ[F]) ≠ 0)
    {d : ℕ} (hq : n * d + 1 = q[F]) (b c : 𝒪[F].unitGroup) (hc : ((c : Fˣ) : F) ^ n = 1)
    (he : (𝒪[F].unitGroupToResidueFieldUnits c : κ[F]) =
      (𝒪[F].unitGroupToResidueFieldUnits b : κ[F]) ^ d)
    (r : E) (hr : r ^ n = algebraMap F E ((b : Fˣ) : F))
    (hgen : IntermediateField.adjoin F ({r} : Set E) = ⊤)
    (a : Fˣ) (k : ℕ) (hk : valuation F a = (k : ℤ)) :
    ψ E a r = (algebraMap F E ((c:Fˣ):F))^k * r := by
  obtain ⟨x,hx,hx0,hxn⟩ := residue_root hn b hr
  have hs (σ : Gal(E/F)) : (σ (x:E))^n = (x:E)^n := by
    rw [hx,← map_pow,hr,σ.commutes]
  have hu : IsUnramified F E := by
    rw [isUnramified_def,← reduce_ker]
    apply bot_unique
    intro σ hσ
    have h : reduceHom σ = 1 := MonoidHom.mem_ker.mp hσ
    have hx' := action_of_reduction hp σ x hx0 1 (by simp) (hs σ)
      (by rw [h,map_one,Units.val_one,map_one,one_mul];rfl)
    have hr' : σ r = r := by simpa [hx] using hx'
    apply Subgroup.mem_bot.mpr
    apply AlgEquiv.coe_toAlgHom_injective
    have had : Algebra.adjoin F ({r} : Set E) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra,hgen]; rfl
    apply AlgHom.ext_of_adjoin_eq_top had
    intro y hy
    obtain rfl : y = r := hy
    exact hr'
  obtain ⟨φ,hφ,_⟩ := IsFrobenius.existsUnique hu
  have hred : reduceHom φ (residue 𝒪[E] x) = (residue 𝒪[E] x) ^ q[F] :=
    hφ.residueField_apply _
  have hφr : φ r = algebraMap F E ((c:Fˣ):F) * r := by
    rw [← hx]
    apply action_of_reduction hp φ x hx0 c hc (hs φ)
    rw [hred,← hq,pow_succ,pow_mul,hxn,he,map_pow]
  rw [hψ.frobenius E φ hφ,hk,zpow_natCast]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,← map_pow,φ.commutes,
      map_pow,hφr,pow_succ,mul_assoc]

end LocalField.NFTame
