/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Field.Defs

@[expose] public section

noncomputable section

namespace ContinuedFraction

variable {K : Type u} [Field K]

def cfEval : List K → K → K
  | [], y => y
  | a :: l, y => a + (cfEval l y)⁻¹

end ContinuedFraction
