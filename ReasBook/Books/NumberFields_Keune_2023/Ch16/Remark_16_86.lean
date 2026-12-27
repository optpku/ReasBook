/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Coprime.Basic

@[expose] public section

namespace GaussianInt

def iota : GaussianIntˣ where
  val := Zsqrtd.sqrtd
  inv := -Zsqrtd.sqrtd
  val_inv := by decide
  inv_val := by decide

theorem coe_iota : (iota : GaussianInt) = Zsqrtd.sqrtd := rfl

variable (quarticResidueSymbol quarticHilbertSymbol : GaussianInt → GaussianInt → GaussianIntˣ)

end GaussianInt
