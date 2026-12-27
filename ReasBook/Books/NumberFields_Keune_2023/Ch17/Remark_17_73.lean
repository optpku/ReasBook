/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Conductor
public import Mathlib.RingTheory.DedekindDomain.Different
public import NumberFields_Keune_2023.Ch1.Definition_1_40
public import NumberFields_Keune_2023.Ch1.Theorem_1_48_Charpoly
public import NumberFields_Keune_2023.Ch17.Proposition_17_75

/-! # Proposition 17.30 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Polynomial

open scoped IntermediateField

universe u v w x

namespace NumberField.Different

def differentElem (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (α : L) : L :=
  aeval α (Algebra.charpoly K α).derivative

theorem differentElem_def (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (α : L) :
    differentElem K α = aeval α (Algebra.charpoly K α).derivative :=
  rfl

theorem charpoly_eq_minpoly_of_adjoin_eq_top {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {α : L} (hα : K⟮α⟯ = ⊤) :
    Algebra.charpoly K α = minpoly K α := by
  rw [Algebra.charpoly_eq_minpoly_pow]
  have h : Module.finrank K⟮α⟯ L = 1 := hα ▸ IntermediateField.finrank_top
  rw [h, pow_one]

theorem differentElem_eq_minpoly {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {α : L} (hα : K⟮α⟯ = ⊤) :
    differentElem K α = aeval α (derivative (minpoly K α)) := by
  rw [differentElem, charpoly_eq_minpoly_of_adjoin_eq_top hα]

section AKLB

variable {A : Type u} {K : Type v} {B : Type w} {L : Type x}
variable [CommRing A] [Field K] [CommRing B] [Field L]
variable [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
variable [IsScalarTower A K L] [IsScalarTower A B L]
variable [IsDomain A] [IsFractionRing A K] [IsFractionRing B L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable [IsIntegralClosure B A L] [IsIntegrallyClosed A] [IsDedekindDomain B]
variable [Module.IsTorsionFree A B]

include K L

theorem differentIdeal_eq_span_differentElem (α : B) (hα : Algebra.adjoin A {α} = ⊤) :
    differentIdeal A B = Ideal.span {aeval α (derivative (minpoly A α))} := differentIdeal_eq_span_aeval_derivative_minpoly (F := K) (E := L) α hα

theorem aeval_derivative_minpoly_mem_differentIdeal_of_adjoin (α : B)
    (hα : Algebra.adjoin A {α} = ⊤) :
    aeval α (derivative (minpoly A α)) ∈ differentIdeal A B := by
  rw [differentIdeal_eq_span_differentElem (K := K) (L := L) α hα]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem algebraMap_aeval_derivative_minpoly_eq_differentElem (α : B) (hα : Algebra.adjoin A {α} = ⊤) :
    algebraMap B L (aeval α (derivative (minpoly A α))) =
      differentElem K (algebraMap B L α) := by
  have hField : Algebra.adjoin K ({algebraMap B L α} : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, eq_top_iff]
    intro x _
    letI := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
    obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective B x
    have hr (b : B) :
        algebraMap B L b ∈ IntermediateField.adjoin K ({algebraMap B L α} : Set L) := by
      have hb : b ∈ Algebra.adjoin A ({α} : Set B) := by simp [hα]
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.mp hx]
        exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L]
        exact IntermediateField.algebraMap_mem _ _
      | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
      | mul x y _ _ hx hy => simpa only [map_mul] using mul_mem hx hy
    exact (IntermediateField.adjoin K ({algebraMap B L α} : Set L)).div_mem (hr _) (hr _)
  have hgen : K⟮algebraMap B L α⟯ = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    simpa only [IntermediateField.adjoin_toSubalgebra, IntermediateField.top_toSubalgebra] using hField
  rw [differentElem_eq_minpoly hgen]
  exact algebraMap_aeval_derivative_minpoly_eq_field (F := K) (E := L) α

end AKLB

end NumberField.Different
