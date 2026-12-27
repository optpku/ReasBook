/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

noncomputable section

namespace RealQuadratic

noncomputable def sqrtField (D : ℤ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.sqrt (D : ℝ)}

noncomputable def conjPair (γ : ℝ) : ℝ × ℝ :=
  (γ, conj γ)

end RealQuadratic
