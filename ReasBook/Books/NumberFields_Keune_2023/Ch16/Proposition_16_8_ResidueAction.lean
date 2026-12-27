/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_ExtendLocal
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArtin
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]

open scoped Pointwise
local notation "𝒜" => Valuation.valuationSubring (ValuativeRel.valuation F)
local notation "ℬ" => Valuation.valuationSubring (ValuativeRel.valuation E)
local notation "𝒟" => ValuationSubring.decompositionSubgroup F ℬ

set_option maxHeartbeats 2000000 in
lemma preserves_integer (σ : Gal(E/F)) {x : E} (hx : x ∈ ℬ) : σ x ∈ ℬ := by
  letI : Module.Finite 𝒜 ℬ := NumberField.LocalField.moduleFinite_canonical_integer
  letI : IsDiscreteValuationRing ℬ := inferInstanceAs (IsDiscreteValuationRing (v₀ E).integer)
  letI : IsFractionRing ℬ E := inferInstanceAs (IsFractionRing (v₀ E).integer E)
  letI : IsIntegralClosure ℬ 𝒜 E := IsIntegralClosure.of_isIntegrallyClosedIn
  have hi : IsIntegral 𝒜 x :=
    (IsIntegralClosure.isIntegral_iff (A := ℬ)).mpr ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨b,hb⟩ := (IsIntegralClosure.isIntegral_iff (A := ℬ)).mp
    (hi.map (σ.restrictScalars 𝒜).toAlgHom)
  change (b : E) = σ x at hb
  exact hb ▸ b.property

lemma stabilizes (σ : Gal(E/F)) : σ ∈ 𝒟 := by
  rw [MulAction.mem_stabilizer_iff]
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (ValuationSubring.mem_smul_pointwise_iff_exists σ x ℬ).mp hx
    exact preserves_integer σ hy
  · intro x hx
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    exact preserves_integer σ⁻¹ hx

lemma smul_comm : SMulCommClass 𝒟 𝒜 ℬ := by
  constructor
  intro σ a b
  apply Subtype.ext
  rw [Algebra.smul_def,Algebra.smul_def]
  change σ.val (algebraMap F E (a : F) * (b : E)) = algebraMap F E (a : F) * σ.val (b : E)
  rw [map_mul,σ.val.commutes]

set_option maxHeartbeats 2000000 in
lemma invariant [IsGalois F E] : Algebra.IsInvariant 𝒜 ℬ 𝒟 := by
  constructor
  intro b hb
  have hm : (b : E) ∈ Set.range (algebraMap F E) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) _).mpr
    intro σ
    exact congrArg Subtype.val (hb ⟨σ,stabilizes σ⟩)
  obtain ⟨a,ha⟩ := hm
  have h : a ∈ 𝒜 := by
    change v₀ F a ≤ 1
    rw [← map_one (v₀ F), ← Valuation.HasExtension.val_map_le_iff (v₀ F) (v₀ E),
      map_one, map_one, ha]
    exact b.property
  exact ⟨⟨a,h⟩,Subtype.ext ha⟩

set_option maxHeartbeats 2000000 in
lemma frobenius_lift [IsGalois F E] :
    ∃ σ : 𝒟, ∀ x : ResidueField ℬ,
      MulSemiringAction.toRingAut 𝒟 (ResidueField ℬ) σ x = x ^ Nat.card (ResidueField 𝒜) := by
  letI : SMulCommClass 𝒟 𝒜 ℬ := smul_comm
  letI : Algebra.IsInvariant 𝒜 ℬ 𝒟 := invariant
  letI : Finite (ℬ ⧸ maximalIdeal ℬ) := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant 𝒜 𝒟 (maximalIdeal ℬ)
  refine ⟨σ,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := residue_surjective x
  have h := hσ.mk_apply y
  rw [Ideal.under_def, IsLocalRing.maximalIdeal_comap] at h
  exact h

end LocalField.NFArtin
