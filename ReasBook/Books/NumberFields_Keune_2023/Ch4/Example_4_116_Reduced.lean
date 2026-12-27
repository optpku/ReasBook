/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_145_Reduced

@[expose] public section

noncomputable section

namespace RealQuadratic

def IsReducedTriple (D : ℤ) (a b c : ℤ) : Prop := ∃ t : Reduced D, t.a = a ∧ t.b = b ∧ t.c = c

def Gamma (m : ℕ) : Set ℝ := {γ | ∃ t : Reduced (fieldDisc m), t.toReal = γ}

end RealQuadratic
