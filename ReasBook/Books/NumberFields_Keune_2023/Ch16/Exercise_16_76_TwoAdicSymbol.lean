/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_72_QuadraticHilbertSymbol
public import NumberFields_Keune_2023.Ch16.Remark_16_73_IntegerUnits
public import NumberFields_Keune_2023.Ch16.Remark_16_74
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

open scoped NumberTheorySymbols

namespace NumberField

def quadraticHilbertSymbolTwoInt (t : ℤ) : ℤ :=
  t / (2 : ℤ) ^ padicValInt 2 t

noncomputable def rationalUnitOfInt (t : ℤ) (ht : t ≠ 0) : ℚˣ :=
  Units.mk0 (t : ℚ) (by exact_mod_cast ht)

@[simp]
theorem rationalUnitOfInt_val (t : ℤ) (ht : t ≠ 0) :
    ((rationalUnitOfInt t ht : ℚˣ) : ℚ) = t :=
  Units.val_mk0 _

end NumberField
