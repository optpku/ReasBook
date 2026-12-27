/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace IsPrimitiveRoot

variable {K : Type u} [Field K] [CharZero K] {ζ : K}

def lambda {k : ℕ} [NeZero k] (hζ : IsPrimitiveRoot ζ k) : 𝓞 K := 1 - hζ.toInteger

end IsPrimitiveRoot
