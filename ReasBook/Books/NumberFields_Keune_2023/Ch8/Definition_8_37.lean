/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Theorem_8_35_Convergence
public import Mathlib.Data.EReal.Basic

@[expose] public section

noncomputable section

namespace NumberTheory.LSeries

open Filter

open scoped Topology

noncomputable def abscissaOfConvergence (f : ℕ → ℂ) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | Converges f (x : ℂ)})

theorem abscissaOfConvergence_def (f : ℕ → ℂ) :
    abscissaOfConvergence f = sInf (Real.toEReal '' {x : ℝ | Converges f (x : ℂ)}) :=
  rfl

end NumberTheory.LSeries
