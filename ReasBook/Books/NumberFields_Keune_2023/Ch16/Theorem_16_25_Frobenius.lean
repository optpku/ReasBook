/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Automatic
public import NumberFields_Keune_2023.Ch16.Proposition_16_8_ResidueAction
public import NumberFields_Keune_2023.Ch16.Exercise_16_100_Ramification
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public section

noncomputable section

universe u v

namespace LocalField

set_option backward.isDefEq.respectTransparency false

section Valuation

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def valuation : Fˣ → ℤ :=
  fun α ↦ -WithZero.log
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (ValuativeRel.valuation F (α : F)))

/-- Defining equation of the valuation `v_F`: it is the negative of the logarithm of the canonical
identification of the value group of `F` with `ℤᵐ⁰`, applied to `ValuativeRel.valuation F`. -/
theorem valuation_def (α : Fˣ) :
    valuation F α = -WithZero.log
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (ValuativeRel.valuation F (α : F))) := rfl

/-- The normalized valuation `v_F` is additive on the unit group of `F`. -/
theorem valuation_mul (α β : Fˣ) : valuation F (α * β) = valuation F α + valuation F β := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  let v := ValuativeRel.valuation F
  have hn (x : Fˣ) : e (v x) ≠ 0 := by simp [v]
  unfold valuation
  rw [Units.val_mul,map_mul,map_mul,WithZero.log_mul (hn α) (hn β)]
  exact neg_add _ _

set_option maxHeartbeats 1600000 in
/-- The normalized valuation `v_F` vanishes exactly on the units of the valuation ring of `F`, i.e.
on the local units `𝒪_F^*`. -/
theorem valuation_eq_zero_iff (α : Fˣ) :
    valuation F α = 0 ↔ α ∈ (ValuativeRel.valuation F).valuationSubring.unitGroup := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  let v := ValuativeRel.valuation F
  have hn : e (v α) ≠ 0 := by simp [v]
  rw [Valuation.mem_unitGroup_iff,valuation_def,neg_eq_zero]
  constructor
  · intro h
    change WithZero.log (e (v α)) = 0 at h
    apply e.injective
    change e (v α) = e 1
    rw [← WithZero.exp_log hn,h,WithZero.exp_zero,map_one]
  · intro h
    rw [h,map_one,WithZero.log_one]

end Valuation

section Unramified

variable (F : Type u) (E : Type v) [Field F] [Field E] [ValuativeRel E] [Algebra F E]

/-- An extension `E : F` of fields with a valuation on `E` is unramified if its inertia subgroup
`V₀` is trivial, i.e. every automorphism of `E` over `F` preserving the valuation ring acts
trivially on the residue class field `𝓀[E]`. -/
def IsUnramified : Prop := inertiaSubgroup F E = ⊥

/-- Defining equation of unramifiedness: `E : F` is unramified if and only if its inertia subgroup
`V₀` is trivial. -/
theorem isUnramified_def : IsUnramified F E ↔ inertiaSubgroup F E = ⊥ := Iff.rfl

end Unramified

section Frobenius

variable (F : Type u) (E : Type v) [Field F] [Field E] [ValuativeRel F] [ValuativeRel E]
  [Algebra F E]

set_option maxHeartbeats 1600000 in
structure IsFrobenius (φ : Gal(E/F)) : Prop where
  isUnramified : IsUnramified F E
  mem_decompositionSubgroup : φ ∈ ValuationSubring.decompositionSubgroup F
    (ValuativeRel.valuation E).valuationSubring
  residueField_apply : ∀ x : IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring,
    MulSemiringAction.toRingAut
        (ValuationSubring.decompositionSubgroup F (ValuativeRel.valuation E).valuationSubring)
        (IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring)
        ⟨φ, mem_decompositionSubgroup⟩ x =
      x ^ Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation F).valuationSubring)

variable {F E}

set_option maxHeartbeats 1600000 in
/-- Constructor for the Frobenius predicate from its three defining conditions: unramifiedness of
`E : F`, membership of `φ` in the decomposition subgroup, and the residue class field action
`x ↦ x ^ Nat.card 𝓀[F]`. -/
def IsFrobenius.ofAxioms {φ : Gal(E/F)} (hunr : IsUnramified F E)
    (hmem : φ ∈ ValuationSubring.decompositionSubgroup F
      (ValuativeRel.valuation E).valuationSubring)
    (hres : ∀ x : IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring,
      MulSemiringAction.toRingAut
          (ValuationSubring.decompositionSubgroup F (ValuativeRel.valuation E).valuationSubring)
          (IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring)
          ⟨φ, hmem⟩ x =
        x ^ Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation F).valuationSubring)) :
    IsFrobenius F E φ :=
  ⟨hunr, hmem, hres⟩

set_option maxHeartbeats 1600000 in
/-- The Frobenius of an unramified extension is unique: two automorphisms of `E` over `F` that are
Frobenius automorphisms coincide. -/
theorem IsFrobenius.eq {φ φ' : Gal(E/F)} (hφ : IsFrobenius F E φ) (hφ' : IsFrobenius F E φ') :
    φ = φ' := by
  let B := (ValuativeRel.valuation E).valuationSubring
  let D := ValuationSubring.decompositionSubgroup F B
  let σ : D := ⟨φ,hφ.mem_decompositionSubgroup⟩
  let τ : D := ⟨φ',hφ'.mem_decompositionSubgroup⟩
  let ρ := MulSemiringAction.toRingAut D (IsLocalRing.ResidueField B)
  have he : ρ σ = ρ τ := RingEquiv.ext fun x =>
    (hφ.residueField_apply x).trans (hφ'.residueField_apply x).symm
  have hm : σ * τ⁻¹ ∈ ValuationSubring.inertiaSubgroup F B := by
    change ρ (σ * τ⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  have hh : φ * φ'⁻¹ ∈ inertiaSubgroup F E := ⟨σ * τ⁻¹,hm,rfl⟩
  rw [hφ.isUnramified,Subgroup.mem_bot] at hh
  exact mul_inv_eq_one.mp hh

set_option maxHeartbeats 1600000 in
theorem IsFrobenius.existsUnique [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [FiniteDimensional F E]
    [IsAbelianGalois F E] (hunr : IsUnramified F E) :
    ∃! φ : Gal(E/F), IsFrobenius F E φ := by
  letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E) :=
    NFArtin.automatic
  obtain ⟨σ,hσ⟩ := NFArtin.frobenius_lift (F := F) (E := E)
  have h : IsFrobenius F E σ.val := ⟨hunr,σ.property,hσ⟩
  exact ⟨σ.val,h,fun _ hu => hu.eq h⟩

end Frobenius

end LocalField
