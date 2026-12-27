/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_14_AllKernels

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFNormOrder
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain NFGlobalize

variable {F : Type u} {Ω : Type v} [Field F] [Field Ω] [Algebra F Ω]

set_option maxHeartbeats 2000000 in
lemma norm_image {A : Type*} [Field A] [Algebra F A] (f : A →ₐ[F] Ω) :
    Algebra.normGroup F f.fieldRange = Algebra.normGroup F A := by
  let j := f.equivFieldRange
  have he (x : Aˣ) : Units.map (Algebra.norm F : f.fieldRange →* F)
      (Units.mapEquiv j.toMulEquiv x) = Units.map (Algebra.norm F : A →* F) x :=
    Units.ext (Algebra.norm_eq_of_algEquiv j (x : A))
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (Units.mapEquiv j.toMulEquiv).surjective y
    exact ⟨z,(he z).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,he z⟩

set_option maxHeartbeats 2000000 in
/-- The forward implication is just transitivity of the norm and needs
neither the local-field nor the Galois hypotheses. -/
lemma norm_antitone (A B : IntermediateField F Ω) [FiniteDimensional F A]
    [FiniteDimensional F B] (h : A ≤ B) : Algebra.normGroup F B ≤ Algebra.normGroup F A := by
  let i : A →ₐ[F] B := IntermediateField.inclusion h
  letI : Algebra A B := i.toRingHom.toAlgebra
  letI : IsScalarTower F A B := .of_algebraMap_eq' i.comp_algebraMap.symm
  letI : FiniteDimensional A B := .right F A B
  rintro _ ⟨x,rfl⟩
  exact ⟨Units.map (Algebra.norm A : B →* A) x,Units.ext
    (Algebra.norm_norm (R := F) (S := A) (a := (x : B)))⟩

set_option maxHeartbeats 2000000 in
lemma reverse_in_layer [FiniteDimensional F Ω] [IsAbelianGalois F Ω]
    (ρ : Fˣ →* Gal(Ω/F)) (hs : Function.Surjective ρ)
    (hn : ∀ (J : IntermediateField F Ω) (x : Fˣ), ρ x ∈ J.fixingSubgroup ↔
      x ∈ Algebra.normGroup F J) (A B : IntermediateField F Ω)
    (h : Algebra.normGroup F B ≤ Algebra.normGroup F A) : A ≤ B := by
  have hfix : B.fixingSubgroup ≤ A.fixingSubgroup := by
    intro σ hσ
    obtain ⟨x,rfl⟩ := hs σ
    exact (hn A x).mpr (h ((hn B x).mp hσ))
  simpa only [IsGalois.fixedField_fixingSubgroup] using fixedField_le hfix

set_option maxHeartbeats 2000000 in
lemma reverse [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (A B : IntermediateField F Ω) [FiniteDimensional F A] [FiniteDimensional F B]
    [IsAbelianGalois F A] [IsAbelianGalois F B]
    (h : Algebra.normGroup F B ≤ Algebra.normGroup F A) : A ≤ B := by
  let L := A ⊔ B
  let i : A →ₐ[F] L := IntermediateField.inclusion le_sup_left
  let j : B →ₐ[F] L := IntermediateField.inclusion le_sup_right
  letI : IsAbelianGalois F L := NFArtin.abelian_sup A B
  obtain ⟨ρ,hs,_,hn⟩ := all_kernels F L
  have hr : i.fieldRange ≤ j.fieldRange :=
    reverse_in_layer ρ hs hn _ _ (by rwa [norm_image,norm_image])
  intro x hx
  obtain ⟨y,hy⟩ := hr (show i ⟨x,hx⟩ ∈ i.fieldRange from ⟨_,rfl⟩)
  have hxy : (y : Ω) = x := congrArg (fun z : L => (z : Ω)) hy
  exact hxy ▸ y.property

end LocalField.NFNormOrder
