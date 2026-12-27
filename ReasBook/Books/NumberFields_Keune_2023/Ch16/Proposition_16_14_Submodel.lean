/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_14_AllOrbits
public import Mathlib.Algebra.Algebra.Hom.Rat

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFNormOrder
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain NFGlobalize
variable {F : Type u} {E : Type v} [Field F] [Field E] [CharZero F] [CharZero E]
    [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
variable {K L : Type v} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

set_option maxHeartbeats 2000000 in
/-- Pull back a local intermediate field to the common global model.
The subgroup fixing the pullback corresponds to the original subgroup. -/
lemma submodel (f : K →ₐ[ℚ] F) (j : L →ₐ[ℚ] E) (e : Gal(E/F) ≃* Gal(L/K))
    (hf : ∀ x : K, algebraMap F E (f x) = j (algebraMap K L x))
    (he : ∀ (σ : Gal(E/F)) (x : L), σ (j x) = j (e σ x))
    (J : IntermediateField F E) (c : J) (hc : J.val c ∈ j.fieldRange) :
    ∃ (B : IntermediateField K L) (g : B →ₐ[ℚ] J),
      c ∈ g.fieldRange ∧ (∀ x : K, algebraMap F J (f x) = g (algebraMap K B x)) ∧
      ∀ τ : Gal(L/K), AlgEquiv.restrictNormalHom B τ = 1 ↔ e.symm τ ∈ J.fixingSubgroup := by
  let H := J.fixingSubgroup.map e.toMonoidHom
  let B := fixedField H
  have hB (x : L) : x ∈ B ↔ j x ∈ J := by
    rw [mem_fixedField_iff,← IsGalois.fixedField_fixingSubgroup J,mem_fixedField_iff]
    constructor
    · intro h σ hσ
      rw [he,h (e σ) ⟨σ,hσ,rfl⟩]
    · rintro h _ ⟨σ,hσ,rfl⟩
      exact j.injective ((he σ x).symm.trans (h σ hσ))
  let g₀ : B →+* J :=
    ((j.toRingHom.comp (algebraMap B L)).codRestrict J.toSubfield.toSubring
      (fun x => (hB x.val).mp x.property))
  let g : B →ₐ[ℚ] J := g₀.toRatAlgHom
  refine ⟨B,g,?_,?_,?_⟩
  · obtain ⟨y,hy⟩ := hc
    change j y = J.val c at hy
    have hy' : y ∈ B := (hB y).mpr (by rw [hy]; exact c.property)
    exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩
  · intro x
    exact Subtype.ext (hf x)
  · intro τ
    change τ.restrictNormal B = 1 ↔ _
    rw [AlgEquiv.restrictNormal_eq_one_iff,← IntermediateField.mem_fixingSubgroup_iff,
      fixingSubgroup_fixedField]
    exact Subgroup.mem_map_equiv

end LocalField.NFNormOrder
