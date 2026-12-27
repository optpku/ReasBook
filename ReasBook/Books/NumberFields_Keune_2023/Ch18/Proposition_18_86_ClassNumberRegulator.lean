/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_81_ClassNumberRegulator
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

noncomputable section

universe u

namespace NumberField

open InfinitePlace Units
open scoped Real

/-- The class number–regulator product `h(F) · Reg(F)` of a number field `F`, where
`h(F) = classNumber F` is the class number and `Reg(F) = regulator F` is the regulator. This is the
numerator of the class number–regulator quotient `Λ(F) = h(F) · Reg(F) / w(F)`. -/
def classNumberRegulator (F : Type u) [Field F] [NumberField F] : ℝ :=
  (classNumber F : ℝ) * regulator F

/-- Unfolding of the class number–regulator product: `h(F) · Reg(F) = classNumber F * regulator F`,
where `h(F)` is the class number and `Reg(F)` the regulator of the number field `F`. -/
theorem classNumberRegulator_def (F : Type u) [Field F] [NumberField F] :
    classNumberRegulator F = (classNumber F : ℝ) * regulator F := rfl

/-- Positivity of the class number–regulator product: `0 < h(F) · Reg(F)`, since the class number
and the regulator of a number field are both positive. -/
theorem classNumberRegulator_pos (F : Type u) [Field F] [NumberField F] :
    0 < classNumberRegulator F :=
  mul_pos (Nat.cast_pos.mpr (classNumber_pos F)) (regulator_pos F)

theorem classNumberRegulator_eq_classNumberRegulatorQuotient_mul_torsionOrder (F : Type u)
    [Field F] [NumberField F] :
    classNumberRegulator F = classNumberRegulatorQuotient F * (torsionOrder F : ℝ) := by
  unfold classNumberRegulator classNumberRegulatorQuotient
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (torsionOrder_ne_zero F))]

end NumberField
