/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Exercise_16_100_Ramification
public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Valuation
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open LocalField IsLocalRing
variable (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]

set_option maxHeartbeats 1200000 in
lemma residue_kernel (B : ValuationSubring E) :
    B.inertiaSubgroup F = (maximalIdeal B).inertia (B.decompositionSubgroup F) := by
  ext g
  change MulSemiringAction.toRingAut (B.decompositionSubgroup F) (ResidueField B) g = 1 ↔
    ∀ x : B, g • x - x ∈ maximalIdeal B
  have h (x : B) : g • x - x ∈ maximalIdeal B ↔ g • residue B x = residue B x := by
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,ResidueField.residue_smul]
  constructor
  · intro hg x
    exact (h x).mpr (DFunLike.congr_fun hg (residue B x))
  · intro hg
    ext z
    obtain ⟨x,rfl⟩ := residue_surjective z
    exact (h x).mp (hg x)

set_option maxHeartbeats 1200000 in
lemma inertia_order [ValuativeRel E] [FiniteDimensional F E] (v : Valuation E ℤᵐ⁰)
    [v.Compatible] :
    ramificationIdx F E = Nat.card ((maximalIdeal v.valuationSubring).inertia
      (v.valuationSubring.decompositionSubgroup F)) := by
  rw [← residue_kernel F, (Valuation.isEquiv_iff_valuationSubring _ _).mp
    (ValuativeRel.isEquiv v (valuation E))]
  unfold ramificationIdx inertiaField inertiaSubgroup
  rw [IntermediateField.finrank_fixedField_eq_card]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).symm.toEquiv

set_option maxHeartbeats 1200000 in
include G in
lemma full_decomposition [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (v : Valuation E ℤᵐ⁰) [v.Compatible] (hv : Function.Surjective v)
    (g : E ≃ₐ[F] E) : g ∈ v.valuationSubring.decompositionSubgroup F := by
  let e := IsGaloisGroup.mulEquivAlgEquiv G F E
  obtain ⟨s,rfl⟩ := e.surjective g
  change e s • v.valuationSubring = _
  have h := stable v F hv s
  rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp (ValuativeRel.isEquiv v (valuation E))]
  apply ValuationSubring.toSubring_injective
  exact h

end NFLocal
