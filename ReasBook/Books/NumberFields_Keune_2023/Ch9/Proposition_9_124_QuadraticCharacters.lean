/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

@[expose] public section

namespace DirichletCharacter

def chiNegOne : DirichletCharacter ℂ 4 := (ZMod.χ₄).ringHomComp (Int.castRingHom ℂ)

def chiTwo : DirichletCharacter ℂ 8 := (ZMod.χ₈).ringHomComp (Int.castRingHom ℂ)

def chiNegTwo : DirichletCharacter ℂ 8 := (ZMod.χ₈').ringHomComp (Int.castRingHom ℂ)

/-- The pointwise value of the `ℂ`-valued character `chiNegOne`, clearing the coefficient change
`Int.castRingHom ℂ`: for `a : ZMod 4` it is the image in `ℂ` of the mathlib value `ZMod.χ₄ a`. -/
theorem chiNegOne_apply (a : ZMod 4) : chiNegOne a = (ZMod.χ₄ a : ℂ) := by
  rfl

/-- The pointwise value of the `ℂ`-valued character `chiTwo`, clearing the coefficient change
`Int.castRingHom ℂ`: for `a : ZMod 8` it is the image in `ℂ` of the mathlib value `ZMod.χ₈ a`. -/
theorem chiTwo_apply (a : ZMod 8) : chiTwo a = (ZMod.χ₈ a : ℂ) := by
  rfl

/-- The pointwise value of the `ℂ`-valued character `chiNegTwo`, clearing the coefficient change
`Int.castRingHom ℂ`: for `a : ZMod 8` it is the image in `ℂ` of the mathlib value `ZMod.χ₈' a`. -/
theorem chiNegTwo_apply (a : ZMod 8) : chiNegTwo a = (ZMod.χ₈' a : ℂ) := by
  rfl

/-- The character `chiNegOne` is quadratic (it takes only the values `0`, `1`, `-1`), inheriting
`ZMod.isQuadratic_χ₄` through the coefficient change `Int.castRingHom ℂ`. -/
theorem isQuadratic_chiNegOne : chiNegOne.IsQuadratic := by
  intro a
  have hc : chiNegOne a = (ZMod.χ₄ a : ℂ) := rfl
  rcases ZMod.isQuadratic_χ₄ a with h | h | h <;> simp [hc, h]

/-- The character `chiTwo` is quadratic (it takes only the values `0`, `1`, `-1`), inheriting
`ZMod.isQuadratic_χ₈` through the coefficient change `Int.castRingHom ℂ`. -/
theorem isQuadratic_chiTwo : chiTwo.IsQuadratic := by
  intro a
  have hc : chiTwo a = (ZMod.χ₈ a : ℂ) := rfl
  rcases ZMod.isQuadratic_χ₈ a with h | h | h <;> simp [hc, h]

/-- The character `chiNegTwo` is quadratic (it takes only the values `0`, `1`, `-1`), inheriting
`ZMod.isQuadratic_χ₈'` through the coefficient change `Int.castRingHom ℂ`. -/
theorem isQuadratic_chiNegTwo : chiNegTwo.IsQuadratic := by
  intro a
  have hc : chiNegTwo a = (ZMod.χ₈' a : ℂ) := rfl
  rcases ZMod.isQuadratic_χ₈' a with h | h | h <;> simp [hc, h]

end DirichletCharacter
