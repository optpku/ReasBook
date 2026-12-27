/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Lemma_16_7_OrbitModel
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public noncomputable section
universe u v
open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain IntermediateField Topology Filter Module
namespace LocalField.NFGlobalize
set_option backward.isDefEq.respectTransparency false
variable {F : Type u} {E : Type v} [Field F] [Field E] [CharZero F] [CharZero E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

set_option maxHeartbeats 2400000 in
/-- The fixed field embeds into F. Restriction of the original action gives
the required Galois group, compatibly with both field embeddings. -/
lemma fixed_model (L : IntermediateField ℚ E) [FiniteDimensional ℚ L]
    (h : ∀ σ : Gal(E/F), ∀ x ∈ L, σ x ∈ L) (hinj : Function.Injective (act L h))
    {a : F} (ha : algebraMap F E a ∈ L) :
    ∃ (K : IntermediateField ℚ L) (f : K →ₐ[ℚ] F) (eG : Gal(E/F) ≃* Gal(L/K)),
      IsGalois K L ∧ a ∈ f.fieldRange ∧
        (∀ x : K, algebraMap F E (f x) = L.val (algebraMap K L x)) ∧
          ∀ (σ : Gal(E/F)) (x : L), σ (L.val x) = L.val (eG σ x) := by
  let ρ := act L h
  let K := fixedField ρ.range
  let eG : Gal(E/F) ≃* Gal(L/K) :=
    (MonoidHom.ofInjective (f := ρ) hinj).trans (subgroupEquivAlgEquiv ρ.range)
  have hg : IsGalois K L := by
    apply IsGalois.of_card_aut_eq_finrank
    exact (Nat.card_congr (subgroupEquivAlgEquiv ρ.range).toEquiv.symm).trans
      (finrank_fixedField_eq_card ρ.range).symm
  let j := IsScalarTower.toAlgHom ℚ F E
  let u := L.val.comp K.val
  let u' : K →ₐ[ℚ] j.fieldRange := u.codRestrict j.fieldRange.toSubalgebra (by
    intro x
    change u x ∈ Set.range (algebraMap F E)
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) _).mpr
    intro σ
    exact congrArg L.val ((mem_fixedField_iff ρ.range _).mp x.property (ρ σ) ⟨σ,rfl⟩))
  let f := j.equivFieldRange.symm.toAlgHom.comp u'
  have hf (x : K) : algebraMap F E (f x) = L.val (algebraMap K L x) :=
    congrArg (fun t : j.fieldRange => t.val) (j.equivFieldRange.apply_symm_apply (u' x))
  let y : L := ⟨_,ha⟩
  have hy : y ∈ K := by
    apply (mem_fixedField_iff ρ.range _).mpr
    rintro _ ⟨σ,rfl⟩
    exact Subtype.ext (σ.commutes a)
  exact ⟨K,f,eG,hg,⟨⟨y,hy⟩,(algebraMap F E).injective (hf ⟨y,hy⟩)⟩,hf,fun _ _ => rfl⟩

end LocalField.NFGlobalize
