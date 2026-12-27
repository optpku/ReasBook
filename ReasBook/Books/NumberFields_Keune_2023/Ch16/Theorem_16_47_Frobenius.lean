/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Residue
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
lemma unit_layer (hψ : IsArtinFamily F ψ) (hn : 0 < n) (hq : n + 1 = q[F])
    (ρ : rootsOfUnity n F ≃* κ[F]ˣ)
    (hρ : ∀ ξ : rootsOfUnity n F, ∃ u : 𝒪[F].unitGroup,
      (u : Fˣ) = (ξ : Fˣ) ∧ ρ ξ = 𝒪[F].unitGroupToResidueFieldUnits u)
    (b : 𝒪[F].unitGroup) (r : E) (hr : r^n = algebraMap F E ((b:Fˣ):F))
    (hgen : IntermediateField.adjoin F ({r} : Set E) = ⊤)
    (t : Fˣ → rootsOfUnity n F)
    (ht : ∀ a, algebraMap F E ((t a : Fˣ):F) = ψ E a r / r) :
    (∀ a, valuation F a = 0 → ρ (t a) = 1) ∧
      ∀ π, valuation F π = 1 → ρ (t π) = 𝒪[F].unitGroupToResidueFieldUnits b := by
  have hr0 : r ≠ 0 := by
    intro he
    rw [he,zero_pow hn.ne'] at hr
    exact (map_ne_zero (algebraMap F E)).mpr b.val.ne_zero hr.symm
  have he (a : Fˣ) : ψ E a r = algebraMap F E ((t a:Fˣ):F) * r :=
    ((eq_div_iff hr0).mp (ht a)).symm
  obtain ⟨x,hx,hx0,hxn⟩ := residue_root hn b hr
  let y := residue 𝒪[E] x
  have hred (a : Fˣ) : reduceHom (ψ E a) y = algebraMap κ[F] κ[E] (ρ (t a) : κ[F]) * y := by
    obtain ⟨u,hu,hru⟩ := hρ (t a)
    rw [hru]
    exact reduce_ratio _ x u (by rw [hx,hu,he])
  have hident (a : Fˣ) (h : reduceHom (ψ E a) = 1) : t a = 1 := by
    have hc := hred a
    rw [h] at hc
    change y = _ at hc
    apply ρ.injective
    rw [map_one]
    apply Units.ext
    apply (algebraMap κ[F] κ[E]).injective
    apply mul_right_cancel₀ hx0
    rw [Units.val_one, map_one, one_mul]
    exact hc.symm
  have hun : IsUnramified F E := by
    rw [isUnramified_def,← reduce_ker]
    apply bot_unique
    intro σ hσ
    obtain ⟨a,rfl⟩ := hψ.surjective E σ
    have ha := hident a (MonoidHom.mem_ker.mp hσ)
    apply Subgroup.mem_bot.mpr
    apply AlgEquiv.coe_toAlgHom_injective
    have had : Algebra.adjoin F ({r} : Set E) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra,hgen]; rfl
    apply AlgHom.ext_of_adjoin_eq_top had
    rintro z hz
    obtain rfl : z = r := hz
    change ψ E a z = z
    rw [he,ha]
    simp
  obtain ⟨φ,hφ,_⟩ := IsFrobenius.existsUnique hun
  constructor
  · intro a ha
    have ht' : ψ E a = 1 := by rw [hψ.frobenius E φ hφ,ha,zpow_zero]
    rw [hident a (by rw [ht',map_one]),map_one]
  · intro π hπ
    have hp : ψ E π = φ := by rw [hψ.frobenius E φ hφ,hπ,zpow_one]
    have hf : reduceHom φ y = y ^ q[F] := hφ.residueField_apply y
    have hh := hred π
    rw [hp,hf,← hq,pow_succ] at hh
    apply Units.ext
    apply (algebraMap κ[F] κ[E]).injective
    exact (mul_right_cancel₀ hx0 hh).symm.trans hxn

end LocalField.NFTame
