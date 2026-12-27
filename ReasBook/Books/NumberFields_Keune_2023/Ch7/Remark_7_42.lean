/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import NumberFields_Keune_2023.Ch7.Theorem_7_46
public import NumberFields_Keune_2023.Ch1.Definition_1_89
public import NumberFields_Keune_2023.Ch1.Corollary_1_81
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

@[expose] public section

noncomputable section

open Module

open scoped NumberField

universe u

namespace Ideal

theorem discriminant_eq_span_singleton_discr (K : Type u) [Field K] [NumberField K] :
    discriminant ℤ ℚ K = span ({NumberField.discr K} : Set ℤ)  := by
  classical
  exact (Ideal.discriminant_eq_span_iff (R := ℤ) (K := ℚ) (L := K)
    (S := 𝓞 K) (NumberField.RingOfIntegers.basis K) (NumberField.integralBasis K)
    (fun i => (NumberField.integralBasis_apply K i).symm) (NumberField.discr K)
    (NumberField.coe_discr K)).mpr (NumberField.RingOfIntegers.basis K).span_eq

end Ideal
