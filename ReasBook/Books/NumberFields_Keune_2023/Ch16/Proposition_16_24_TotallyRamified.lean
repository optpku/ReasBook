/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_23_Valuation
public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Frobenius
public import Mathlib.RingTheory.Valuation.Extension

@[expose] public section

noncomputable section

universe u v

namespace LocalField

open Module IsLocalRing
local notation "v₀" => ValuativeRel.valuation
set_option backward.isDefEq.respectTransparency false

section ResidueField

variable (F : Type u) (E : Type v) [Field F] [Field E] [ValuativeRel F] [ValuativeRel E]
  [Algebra F E]

/-- The residue class field `𝓀[F]` of the valuation ring of `F`. -/
abbrev residueField (F : Type u) [Field F] [ValuativeRel F] : Type u :=
  IsLocalRing.ResidueField (ValuativeRel.valuation F).valuationSubring

/-- The residue class field `𝓀[F]` is the residue field of the valuation ring `𝓞_F` of `F`. -/
theorem residueField_def :
    residueField F = IsLocalRing.ResidueField (ValuativeRel.valuation F).valuationSubring := by
  rfl

/-- The residue class field `𝓀[E]` of an extension `E : F` of valuative fields, with valuations
extending one another, regarded as an algebra over `𝓀[F]` through the residue field map of
`𝓞_F → 𝓞_E`. -/
@[reducible] def residueFieldAlgebra [Valuation.HasExtension (ValuativeRel.valuation F)
    (ValuativeRel.valuation E)] : Algebra (residueField F) (residueField E) :=
  inferInstanceAs <| Algebra (residueField F) (residueField E)

/-- The `𝓀[F]`-algebra structure on `𝓀[E]` is the canonical residue field algebra of the local
map `𝓞_F → 𝓞_E`. -/
theorem residueFieldAlgebra_def [Valuation.HasExtension (ValuativeRel.valuation F)
    (ValuativeRel.valuation E)] :
    residueFieldAlgebra F E =
      inferInstanceAs <| Algebra (residueField F) (residueField E) := by
  rfl

set_option maxHeartbeats 1200000 in
def residueFieldMap [Valuation.HasExtension (ValuativeRel.valuation F)
    (ValuativeRel.valuation E)] :
    (ValuativeRel.valuation F).valuationSubring ⧸
        IsLocalRing.maximalIdeal (ValuativeRel.valuation F).valuationSubring →+*
      (ValuativeRel.valuation E).valuationSubring ⧸
        IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal (ValuativeRel.valuation F).valuationSubring)
      (IsLocalRing.residue (ValuativeRel.valuation E).valuationSubring |>.comp
        (algebraMap (ValuativeRel.valuation F).valuationSubring
          (ValuativeRel.valuation E).valuationSubring))
      (fun a ha ↦ IsLocalRing.residue_eq_zero_iff _ |>.mpr
        (map_nonunit (algebraMap (ValuativeRel.valuation F).valuationSubring
          (ValuativeRel.valuation E).valuationSubring) a ha))

set_option maxHeartbeats 1200000 in
/-- The residue field map sends the residue class of an integral element `x : 𝓞_F` to the residue
class of its image in `𝓞_E`. -/
theorem residueFieldMap_apply [Valuation.HasExtension (ValuativeRel.valuation F)
    (ValuativeRel.valuation E)] (x : (ValuativeRel.valuation F).valuationSubring) :
    residueFieldMap F E (IsLocalRing.residue (ValuativeRel.valuation F).valuationSubring x) =
      IsLocalRing.residue (ValuativeRel.valuation E).valuationSubring
        (algebraMap (ValuativeRel.valuation F).valuationSubring
          (ValuativeRel.valuation E).valuationSubring x) := by
  rfl

end ResidueField

section TotallyRamified

variable (F : Type u) (E : Type v) [Field F] [Field E] [ValuativeRel F] [ValuativeRel E]
  [Algebra F E]

class IsTotallyRamified [Valuation.HasExtension (ValuativeRel.valuation F)
    (ValuativeRel.valuation E)] : Prop where
  /-- The residue class field map `𝓀[F] →+* 𝓀[E]` is surjective. -/
  residueFieldMap_surjective : Function.Surjective (residueFieldMap F E)

variable {F E}

/-- An extension `E : F` of valuative fields is totally ramified exactly when the residue class
field map `𝓀[F] →+* 𝓀[E]` is surjective. -/
theorem isTotallyRamified_iff_residueFieldMap_surjective
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation E)] :
    IsTotallyRamified F E ↔ Function.Surjective (residueFieldMap F E) := by
  exact ⟨fun h => h.1, fun h => ⟨h⟩⟩

/-- Total ramification in terms of the degree of the residue extension. -/
theorem isTotallyRamified_iff_residueDegree_one [(v₀ F).HasExtension (v₀ E)] :
    IsTotallyRamified F E ↔ finrank (residueField F) (residueField E) = 1 := by
  rw [isTotallyRamified_iff_residueFieldMap_surjective,
    Algebra.finrank_eq_one_iff_bijective_algebraMap]
  change Function.Surjective (algebraMap (residueField F) (residueField E)) ↔ _
  exact ⟨fun h => ⟨(algebraMap (residueField F) (residueField E)).injective, h⟩, fun h => h.2⟩

/-- Constructor of total ramification from surjectivity of the residue class field map; it is kept
as a named theorem because the surjectivity hypothesis is not an instance argument. -/
theorem IsTotallyRamified.of_residueFieldMap_surjective
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation E)]
    (h : Function.Surjective (residueFieldMap F E)) : IsTotallyRamified F E := ⟨h⟩

set_option maxHeartbeats 1200000 in
/-- Total ramification is transitive: if `E : F` and `K : E` are totally ramified, then
`K : F` is totally ramified. This is a theorem rather than an instance because its `K` cannot be
found by typeclass synthesis. -/
theorem IsTotallyRamified.trans {K : Type*} [Field K] [ValuativeRel K] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation E)]
    [Valuation.HasExtension (ValuativeRel.valuation E) (ValuativeRel.valuation K)]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation K)]
    [IsTotallyRamified F E] [IsTotallyRamified E K] : IsTotallyRamified F K := by
  constructor
  intro z
  obtain ⟨y, rfl⟩ := IsTotallyRamified.residueFieldMap_surjective (F := E) (E := K) z
  obtain ⟨x, rfl⟩ := IsTotallyRamified.residueFieldMap_surjective (F := F) (E := E) y
  obtain ⟨t, rfl⟩ := residue_surjective x
  refine ⟨residue _ t, ?_⟩
  rw [residueFieldMap_apply, residueFieldMap_apply, residueFieldMap_apply]
  apply congrArg (residue _)
  exact Subtype.ext (IsScalarTower.algebraMap_apply F E K (t : F))

set_option maxHeartbeats 1200000 in
/-- For a finite Galois extension `E : F` of local fields, total ramification is equivalent
to the ramification index `e(E : F)` being the full degree `[E : F]`. -/
theorem isTotallyRamified_iff_ramificationIdx_eq_finrank [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsGalois F E] [Valuation.HasExtension (ValuativeRel.valuation F)
      (ValuativeRel.valuation E)] :
    IsTotallyRamified F E ↔ ramificationIdx F E = Module.finrank F E := by
  letI : Finite (residueField F) := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite (residueField E) := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  let ρ := NFArtin.reduceHom (F := F) (E := E)
  have he : ramificationIdx F E = Nat.card ρ.ker := by
    unfold ramificationIdx inertiaField
    rw [IntermediateField.finrank_fixedField_eq_card, ← NFArtin.reduce_ker]
  have hd : finrank F E =
      finrank (residueField F) (residueField E) * Nat.card ρ.ker := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank,
      Subgroup.card_eq_card_quotient_mul_card_subgroup ρ.ker]
    exact congrArg (· * Nat.card ρ.ker) (Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective ρ NFArtin.reduce_surjective).toEquiv)
  rw [isTotallyRamified_iff_residueDegree_one, he, hd]
  constructor
  · intro h
    rw [h, one_mul]
  · intro h
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.symm.trans (one_mul _).symm)

end TotallyRamified

section Uniformizer

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 1200000 in
/-- The residue degree `f_F(E)` of an extension `E : F` of local fields is `1`, i.e. the residue
class field map `𝓀[F] → 𝓀[E]` is an isomorphism. -/
theorem residueFieldMap_bijective_iff_isTotallyRamified
    [Finite (residueField F)] {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation E)] :
    Function.Bijective (residueFieldMap F E) ↔ IsTotallyRamified F E := by
  rw [isTotallyRamified_iff_residueFieldMap_surjective]
  exact ⟨fun h => h.2, fun h => ⟨(algebraMap (residueField F) (residueField E)).injective, h⟩⟩

end Uniformizer

section NormGroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 1200000 in
theorem normGroup_contains_uniformizer_iff {E : Type v} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [IsAbelianGalois F E] [Valuation.HasExtension (ValuativeRel.valuation F)
      (ValuativeRel.valuation E)] :
    ((∃ π : Fˣ, valuation F π = 1 ∧ π ∈ Algebra.normGroup F E) ↔
      IsTotallyRamified F E) := by
  rw [isTotallyRamified_iff_residueDegree_one]
  constructor
  · rintro ⟨π, hπ, x, rfl⟩
    rw [NFUnitNorm.norm_valuation] at hπ
    apply Nat.eq_one_of_dvd_one
    apply Int.ofNat_dvd.mp
    exact ⟨valuation E x, hπ.symm⟩
  · intro hf
    obtain ⟨x, hx⟩ := NFArtin.uniformizer E
    refine ⟨Units.map (Algebra.norm F) x, ?_, x, rfl⟩
    rw [NFUnitNorm.norm_valuation, hx, hf, Nat.cast_one, one_mul]

theorem normGroup_contains_uniformizer_of_isTotallyRamified {E : Type v} [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E] [Valuation.HasExtension
      (ValuativeRel.valuation F) (ValuativeRel.valuation E)] [IsTotallyRamified F E] :
    ∃ π : Fˣ, valuation F π = 1 ∧ π ∈ Algebra.normGroup F E :=
  normGroup_contains_uniformizer_iff.mpr (inferInstance : IsTotallyRamified F E)

theorem isTotallyRamified_of_normGroup_contains_uniformizer {E : Type v} [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E] [Valuation.HasExtension
      (ValuativeRel.valuation F) (ValuativeRel.valuation E)]
    (h : ∃ π : Fˣ, valuation F π = 1 ∧ π ∈ Algebra.normGroup F E) :
    IsTotallyRamified F E :=
  normGroup_contains_uniformizer_iff.mp h

end NormGroup

end LocalField
