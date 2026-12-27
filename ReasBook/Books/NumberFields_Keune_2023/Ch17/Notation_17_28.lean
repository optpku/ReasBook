/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

noncomputable section

namespace NumberField

namespace Ramification

def psi (φ : ℝ ≃ₜ ℝ) : ℝ ≃ₜ ℝ :=
  φ.symm

end Ramification

end NumberField
