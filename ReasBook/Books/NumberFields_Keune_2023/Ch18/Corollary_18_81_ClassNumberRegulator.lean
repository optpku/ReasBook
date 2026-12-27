/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

noncomputable section

universe u

namespace NumberField

open InfinitePlace Units
open scoped Real

def classNumberRegulatorQuotient (F : Type u) [Field F] [NumberField F] : ℝ :=
  (classNumber F : ℝ) * regulator F / (torsionOrder F : ℝ)

end NumberField
