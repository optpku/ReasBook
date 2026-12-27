/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Example_18_161_AbelianClosure
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.PontryaginDual

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

abbrev maximalAbelianExtension : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.abelianClosure K (AlgebraicClosure K)

end NumberField
