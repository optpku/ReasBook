/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch3.Proposition_3_1_NumberRing
public import NumberFields_Keune_2023.Ch3.Exercise_3_55_NumberRing
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Proposition 3.1 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

theorem IsNumberRing.eq_ringOfIntegers_of_isDedekindDomain (R : Subring K)
    [IsNumberRing R] [IsDedekindDomain R] : R = (integralClosure ℤ K).toSubring := le_antisymm (IsNumberRing.le_integralClosure R)
      (IsIntegrallyClosedIn.ringOfIntegers_le_of_isDedekindDomain R)

theorem IsNumberRing.eq_ringOfIntegers_iff_integralClosure_le (R : Subring K) [IsNumberRing R] :
    R = (integralClosure ℤ K).toSubring ↔ (integralClosure ℤ K).toSubring ≤ R := ⟨fun e ↦ e.ge, fun h ↦ le_antisymm (IsNumberRing.le_integralClosure R) h⟩

theorem IsNumberRing.le_integralClosure_of_isDedekindDomain (R : Subring K)
    [IsNumberRing R] [IsDedekindDomain R] : R ≤ (integralClosure ℤ K).toSubring := IsNumberRing.le_integralClosure R

theorem IsNumberRing.integralClosure_le_of_isDedekindDomain (R : Subring K)
    [IsNumberRing R] [IsDedekindDomain R] : (integralClosure ℤ K).toSubring ≤ R := IsIntegrallyClosedIn.ringOfIntegers_le_of_isDedekindDomain R

end NumberField
