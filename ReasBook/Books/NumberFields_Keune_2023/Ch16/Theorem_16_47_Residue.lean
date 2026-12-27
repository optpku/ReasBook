/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Reduction

@[expose] public noncomputable section
universe u
open scoped WithZero
namespace LocalField.NFTame
set_option backward.isDefEq.respectTransparency false
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open IsLocalRing NFArtin
local notation "v₀" => ValuativeRel.valuation
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (v₀ K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (v₀ K)
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [(v₀ F).HasExtension (v₀ E)]

set_option maxHeartbeats 1600000 in
/-- A radical of a unit is itself a unit, and its reduction obeys the
same power equation under the residue extension. -/
lemma residue_root (hn : 0 < n) (b : 𝒪[F].unitGroup) {r : E}
    (hr : r ^ n = algebraMap F E ((b : Fˣ) : F)) :
    ∃ x : 𝒪[E], (x : E) = r ∧ residue 𝒪[E] x ≠ 0 ∧
      residue 𝒪[E] x ^ n =
        algebraMap κ[F] κ[E] (𝒪[F].unitGroupToResidueFieldUnits b : κ[F]) := by
  have hv : v₀ E r = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp
    rw [← map_pow, hr, Valuation.HasExtension.val_map_eq_one_iff (v₀ F) (v₀ E)]
    exact (Valuation.mem_unitGroup_iff F (v₀ F) _).mp b.property
  let x : 𝒪[E] := ⟨r,hv.le⟩
  have hp : x^n = algebraMap 𝒪[F] 𝒪[E] (𝒪[F].unitGroupMulEquiv b : 𝒪[F]) :=
    Subtype.ext hr
  have h : residue 𝒪[E] x ^ n =
        algebraMap κ[F] κ[E] (𝒪[F].unitGroupToResidueFieldUnits b : κ[F]) := by
    rw [← map_pow, hp]
    rfl
  refine ⟨x,rfl,?_,h⟩
  intro he
  rw [he,zero_pow hn.ne'] at h
  exact (map_ne_zero (algebraMap κ[F] κ[E])).mpr
    (𝒪[F].unitGroupToResidueFieldUnits b).ne_zero h.symm

set_option maxHeartbeats 1600000 in
lemma reduce_ratio (σ : Gal(E/F)) (x : 𝒪[E]) (u : 𝒪[F].unitGroup)
    (h : σ (x : E) = algebraMap F E ((u : Fˣ) : F) * (x : E)) :
    reduceHom σ (residue 𝒪[E] x) =
      algebraMap κ[F] κ[E] (𝒪[F].unitGroupToResidueFieldUnits u : κ[F]) * residue 𝒪[E] x := by
  let y : 𝒪[E] := ⟨σ (x:E),preserves_integer σ x.property⟩
  have hy : y = algebraMap 𝒪[F] 𝒪[E] (𝒪[F].unitGroupMulEquiv u : 𝒪[F]) * x :=
    Subtype.ext h
  change residue 𝒪[E] y = _
  rw [hy,map_mul]
  rfl

end LocalField.NFTame
