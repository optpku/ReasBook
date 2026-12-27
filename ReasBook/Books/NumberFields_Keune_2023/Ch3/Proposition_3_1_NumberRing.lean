/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch3.Exercise_3_55_NumberRing
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

theorem IsNumberRing.le_integralClosure (R : Subring K) [IsNumberRing R] :
    R ≤ (integralClosure ℤ K).toSubring := by
  intro x hx
  letI := IsNumberRing.finite (R := R)
  exact (Algebra.IsIntegral.isIntegral (R := ℤ) (⟨x,hx⟩ : R)).algebraMap

/-- A number ring spans its ambient number field over the rationals, so this
field is also its fraction field. -/
private theorem fractionRing_of_numberRing (R : Subring K) [IsNumberRing R] : IsFractionRing R K := by
  let f : FractionRing R →+* K := IsFractionRing.lift (g := R.subtype) Subtype.val_injective
  have hf (x : R) : f (algebraMap R (FractionRing R) x) = x :=
    IsFractionRing.lift_algebraMap _ x
  have hle : Submodule.span ℚ (R : Set K) ≤ f.toRatAlgHom.range.toSubmodule := by
    apply Submodule.span_le.mpr
    intro x hx
    exact ⟨algebraMap R (FractionRing R) ⟨x,hx⟩, hf ⟨x,hx⟩⟩
  rw [IsNumberRing.span_eq_top] at hle
  apply IsFractionRing.of_field
  intro x
  obtain ⟨y,hy⟩ := hle (show x ∈ (⊤ : Submodule ℚ K) from trivial)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R y
  exact ⟨a,b,hy.symm.trans (by change f (_ / _) = _; rw [map_div₀, hf, hf]; rfl)⟩

theorem IsIntegrallyClosedIn.ringOfIntegers_le_of_isDedekindDomain (R : Subring K)
    [IsNumberRing R] [IsDedekindDomain R] : (integralClosure ℤ K).toSubring ≤ R := by
  letI := fractionRing_of_numberRing R
  intro x hx
  have h : IsIntegral ℤ x := hx
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h.tower_top : IsIntegral R x)
  exact hy ▸ y.property

theorem IsNumberRing.isNumberRing_iff (R : Subring K) :
    IsNumberRing R ↔ Module.Finite ℤ R ∧ Submodule.span ℚ (R : Set K) = ⊤ := ⟨fun h ↦ ⟨h.finite,h.span_eq_top⟩,fun h ↦ ⟨h.1,h.2⟩⟩

end NumberField
