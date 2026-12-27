/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Exercise_1_129_QuadraticField
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public section

/-- The canonical instance recording that `ℚ(√m)` is an abelian Galois extension of `ℚ` for a
squarefree integer `m ≠ 1`; this lets `IsCyclotomicExtension.Rat.conductor` be applied to
`QuadraticField m` by ordinary instance search. -/
instance QuadraticField.instIsAbelianGalois (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] :
    IsAbelianGalois ℚ (QuadraticField m) :=
  IsAbelianGalois.of_isCyclic (K := ℚ) (L := QuadraticField m)
