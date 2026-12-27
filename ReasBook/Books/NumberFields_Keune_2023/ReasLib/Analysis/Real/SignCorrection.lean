/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.Real.Sign

@[expose] public section

namespace Real

noncomputable def signCorrection (a b : ℝ) : ℝ := if a < 0 ∧ b < 0 then -1 else 1

end Real
