/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Family
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Prescription
public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Uniformizers
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Frobenius
public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Theorem 16.20 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

namespace LocalField

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
@[mk_iff]
structure IsArtinFamily (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (ψ : (E : Type v) → [Field E] → [Algebra F E] → [FiniteDimensional F E] →
      [IsAbelianGalois F E] → Fˣ →* Gal(E/F)) : Prop where
  ker_eq_normGroup : ∀ (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsAbelianGalois F E], (ψ E).ker = Algebra.normGroup F E
  surjective : ∀ (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsAbelianGalois F E], Function.Surjective (ψ E)
  restrict : ∀ (L E : Type v) [Field L] [Field E] [Algebra F L] [Algebra F E]
    [FiniteDimensional F L] [FiniteDimensional F E] [IsAbelianGalois F L]
    [IsAbelianGalois F E] (i : E →ₐ[F] L) (α : Fˣ),
      NFArtin.restrictAlong i (ψ L α) = ψ E α
  frobenius : ∀ (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [IsAbelianGalois F E] (φ : Gal(E/F)), IsFrobenius F E φ → ∀ α : Fˣ,
      ψ E α = φ ^ (valuation F α)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {ψ : (E : Type v) → [Field E] → [Algebra F E] → [FiniteDimensional F E] →
  [IsAbelianGalois F E] → Fˣ →* Gal(E/F)}

theorem IsArtinFamily.consistency (h : IsArtinFamily F ψ)
    (L : Type v) [Field L] [Algebra F L] [FiniteDimensional F L] [IsAbelianGalois F L]
    (K : IntermediateField F L) (α : Fˣ) :
    ψ K α = AlgEquiv.restrictNormalHom K (ψ L α) :=
  (h.restrict L K K.val α).symm

set_option maxHeartbeats 2000000 in
def IsArtinFamily.ofAxioms
    (hker : ∀ (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
      [IsAbelianGalois F E], (ψ E).ker = Algebra.normGroup F E)
    (hsurj : ∀ (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
      [IsAbelianGalois F E], Function.Surjective (ψ E))
    (hcons : ∀ (L E : Type v) [Field L] [Field E] [Algebra F L] [Algebra F E]
      [FiniteDimensional F L] [FiniteDimensional F E] [IsAbelianGalois F L]
      [IsAbelianGalois F E] (i : E →ₐ[F] L) (α : Fˣ),
        NFArtin.restrictAlong i (ψ L α) = ψ E α)
    (hfrob : ∀ (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
      [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
      [IsAbelianGalois F E] (φ : Gal(E/F)), IsFrobenius F E φ → ∀ α : Fˣ,
        ψ E α = φ ^ (valuation F α)) :
    IsArtinFamily F ψ :=
  ⟨hker, hsurj, hcons, hfrob⟩

noncomputable def IsArtinFamily.quotientEquiv (h : IsArtinFamily F ψ)
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E] :
    Fˣ ⧸ Algebra.normGroup F E ≃* Gal(E/F) :=
  (QuotientGroup.quotientMulEquivOfEq (h.ker_eq_normGroup E).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (ψ E) (h.surjective E))

theorem IsArtinFamily.quotientEquiv_mk (h : IsArtinFamily F ψ)
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    (α : Fˣ) : h.quotientEquiv E (QuotientGroup.mk α) = ψ E α := rfl

variable {ϑ : (E : Type v) → [Field E] → [Algebra F E] → [FiniteDimensional F E] →
  [IsAbelianGalois F E] → Fˣ →* Gal(E/F)}

set_option maxHeartbeats 2000000 in
theorem IsArtinFamily.mem_cyclic (hψ : IsArtinFamily F ψ) (hϑ : IsArtinFamily F ϑ)
    (L : Type v) [Field L] [Algebra F L] [FiniteDimensional F L] [IsAbelianGalois F L]
    (a : Fˣ) : ψ L a ∈ Subgroup.zpowers (ϑ L a) := by
  let H := Subgroup.zpowers (ϑ L a)
  let K := IntermediateField.fixedField H
  have h1 : ϑ K a = 1 := by
    rw [hϑ.consistency]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply K (ϑ L a) x).trans
      ((IntermediateField.mem_fixedField_iff H _).mp x.property _ (Subgroup.mem_zpowers _))
  have h2 : ψ K a = 1 := by
    rw [← MonoidHom.mem_ker, hψ.ker_eq_normGroup K,← hϑ.ker_eq_normGroup K,
      MonoidHom.mem_ker,h1]
  rw [hψ.consistency] at h2
  change ψ L a ∈ H
  rw [← IntermediateField.fixingSubgroup_fixedField H,
    IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (AlgEquiv.restrictNormalHom_apply K (ψ L a) ⟨x,hx⟩).symm.trans
    (congrArg (fun g : Gal(K/F) => (g ⟨x,hx⟩).val) h2)

set_option maxHeartbeats 2000000 in
theorem IsArtinFamily.eq_on_uniformizer (hψ : IsArtinFamily F ψ) (hϑ : IsArtinFamily F ϑ)
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    (π : Fˣ) (hπ : valuation F π = 1) : ψ E π = ϑ E π := by
  obtain ⟨L,U,l,r,a,b,v,t,dl,gl,du,gu,hl,hu,hd,⟨i⟩,⟨j⟩⟩ :=
    NFArtin.common_layer (F := F) (E := E)
  obtain ⟨φ,hφ,_⟩ := IsFrobenius.existsUnique hu
  letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation U) :=
    NFArtin.automatic
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (hψ.mem_cyclic hϑ L π)
  have hkU := congrArg (NFArtin.restrictAlong j) hk
  rw [map_zpow,hϑ.restrict,hψ.restrict,hϑ.frobenius U φ hφ,hψ.frobenius U φ hφ,
    hπ,zpow_one] at hkU
  have hdv : (Module.finrank F E : ℤ) ∣ k - 1 := by
    rw [← hd,← NFArtin.frobenius_order hφ,orderOf_dvd_sub_iff_zpow_eq_zpow,zpow_one]
    exact hkU
  have hkE := congrArg (NFArtin.restrictAlong i) hk
  rw [map_zpow,hϑ.restrict,hψ.restrict] at hkE
  have ho : orderOf (ϑ E π) ∣ Module.finrank F E := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact orderOf_dvd_natCard _
  have hh : (ϑ E π)^k = (ϑ E π)^(1 : ℤ) :=
    orderOf_dvd_sub_iff_zpow_eq_zpow.mp (dvd_trans (Int.natCast_dvd_natCast.mpr ho) hdv)
  rw [zpow_one] at hh
  exact hkE.symm.trans hh

theorem eq_of_isArtinFamily (hψ : IsArtinFamily F ψ) (hϑ : IsArtinFamily F ϑ)
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E] :
    ψ E = ϑ E :=
  NFArtin.ext_on_uniformizers _ _ (hψ.eq_on_uniformizer hϑ E)

theorem arithmetic_isArtinFamily [CharZero F] :
    IsArtinFamily F (fun (E : Type v) _ _ _ _ => NFArithmetic.arithmetic F E) where
  ker_eq_normGroup E := NFArithmetic.arithmetic_ker F E
  surjective E := NFArithmetic.arithmetic_surjective F E
  restrict := by
    intro L E _ _ _ _ _ _ _ _ i a
    exact NFArithmetic.arithmetic_restrict E L i a
  frobenius := by
    intro E _ _ _ _ _ _ _ φ hφ a
    exact NFArithmetic.arithmetic_frobenius E φ hφ a

set_option maxHeartbeats 2000000 in
theorem eq_arithmetic_of_isArtinFamily [CharZero F] (hψ : IsArtinFamily F ψ)
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E] :
    ψ E = NFArithmetic.arithmetic F E :=
  eq_of_isArtinFamily hψ arithmetic_isArtinFamily E

end LocalField

namespace LocalField

noncomputable section

open scoped ValuativeRel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [hF : IsNonarchimedeanLocalField F]

-- This concrete construction uses the p-adic scope of §16.1 (printed pp. 407–408).
variable [CharZero F]
include hF

theorem finiteArithmeticReciprocity_existsUnique (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsAbelianGalois F E] (a : Fˣ) :
    ∃! σ : Gal(E/F), IsFiniteArithmeticReciprocity E a σ :=
  NFArithmetic.exists_unique E a

def finiteArithmeticReciprocity (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsAbelianGalois F E] (a : Fˣ) : Gal(E/F) :=
  NFArithmetic.value E a

theorem finiteArithmeticReciprocity_spec (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsAbelianGalois F E] (a : Fˣ) :
    IsFiniteArithmeticReciprocity E a (finiteArithmeticReciprocity E a) :=
  NFArithmetic.value_spec E a

theorem finiteArithmeticReciprocity_unramified
    (E : IntermediateField F (AlgebraicClosure F)) [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [FiniteDimensional F E] [IsAbelianGalois F E]
    (hE : Continuous (algebraMap F E)) (φ : Gal(E/F)) (hφ : IsFrobenius F E φ) (a : Fˣ) :
    finiteArithmeticReciprocity E a = φ ^ valuation F a :=
  NFArithmetic.value_unramified E hφ a

theorem finiteArithmeticReciprocity_eq_arithmetic
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    [IsAbelianGalois F E] (a : Fˣ) :
    finiteArithmeticReciprocity E a = NFArithmetic.arithmetic F E a := by
  rw [NFArithmetic.arithmetic_layer]
  rfl

end

end LocalField
