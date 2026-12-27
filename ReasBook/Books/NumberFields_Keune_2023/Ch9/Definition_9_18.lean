/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Data.Complex.Basic

@[expose] public section

universe u

namespace MulChar

noncomputable def principalCharacter (G : Type u) [CommGroup G] : MulChar G ℂ := 1

end MulChar
