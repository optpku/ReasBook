/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

noncomputable section

open Polynomial

open scoped IntermediateField

namespace RealQuadratic

noncomputable def basisDisc (δ : ℝ) : ℚ := (minpoly ℚ δ).discr

end RealQuadratic
