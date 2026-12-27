/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Proposition_11_24
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

@[expose] public section

noncomputable section

open Polynomial

open scoped WithZero

universe u v w x

section LocalField

variable {F : Type u} {E : Type v}
variable [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
variable [Algebra F E] [FiniteDimensional F E]

theorem exists_adjoin_eq_top_of_isNonarchimedeanLocalField
    (vF : Valuation F ℤᵐ⁰) (vE : Valuation E ℤᵐ⁰) [vF.Compatible] [vE.Compatible]
    [vF.HasExtension vE] : ∃ γ : vE.integer, Algebra.adjoin vF.integer {γ} = ⊤ :=
  NumberField.LocalField.exists_integer_adjoin_eq_top vF vE

end LocalField

section AKLB

variable {A : Type u} {F : Type v} {B : Type w} {E : Type x}
variable [CommRing A] [Field F] [CommRing B] [Field E]
variable [Algebra A F] [Algebra B E] [Algebra A B] [Algebra F E] [Algebra A E]
variable [IsScalarTower A F E] [IsScalarTower A B E]
variable [IsDomain A] [IsFractionRing A F] [FiniteDimensional F E] [Algebra.IsSeparable F E]
variable [IsIntegralClosure B A E] [IsIntegrallyClosed A] [IsDedekindDomain B]
variable [Module.IsTorsionFree A B]

section Monogenic

include F E

theorem differentIdeal_eq_span_aeval_derivative_minpoly (γ : B) (hγ : Algebra.adjoin A {γ} = ⊤) :
    differentIdeal A B = Ideal.span {aeval γ (derivative (minpoly A γ))} := by
  have hField : Algebra.adjoin F ({algebraMap B E γ} : Set E) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, eq_top_iff]
    intro x _
    letI := IsIntegralClosure.isFractionRing_of_finite_extension A F E B
    obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective B x
    have hr (b : B) :
        algebraMap B E b ∈ IntermediateField.adjoin F ({algebraMap B E γ} : Set E) := by
      have hb : b ∈ Algebra.adjoin A ({γ} : Set B) := by simp [hγ]
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.mp hx]
        exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A F E]
        exact IntermediateField.algebraMap_mem _ _
      | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
      | mul x y _ _ hx hy => simpa only [map_mul] using mul_mem hx hy
    exact (IntermediateField.adjoin F ({algebraMap B E γ} : Set E)).div_mem (hr _) (hr _)
  have h := conductor_mul_differentIdeal A F E γ hField
  rwa [conductor_eq_top_of_adjoin_eq_top hγ, Ideal.top_mul] at h

theorem aeval_derivative_minpoly_mem_differentIdeal (γ : B) (hγ : Algebra.adjoin A {γ} = ⊤) :
    aeval γ (derivative (minpoly A γ)) ∈ differentIdeal A B := by
  rw [differentIdeal_eq_span_aeval_derivative_minpoly (F := F) (E := E) γ hγ]
  exact Ideal.subset_span (Set.mem_singleton _)

end Monogenic

theorem algebraMap_aeval_derivative_minpoly_eq_field (γ : B) :
    algebraMap B E (aeval γ (derivative (minpoly A γ))) =
      aeval (algebraMap B E γ) (derivative (minpoly F (algebraMap B E γ))) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions F E (IsIntegralClosure.isIntegral A E γ),
    derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]

end AKLB
