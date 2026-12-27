/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section

universe u

namespace NumberField

/-- The element `λ = 1 + i` of the Gaussian integers `ℤ[i]`, where `i = Zsqrtd.sqrtd`. It is the
unique prime of `ℤ[i]` above `2`, and `(λ) ^ 2 = (i)` in `ℤ[i]`. -/
def gaussianLambda : GaussianInt :=
  1 + Zsqrtd.sqrtd

/-- The definitional unfolding of `NumberField.gaussianLambda`: `λ = 1 + Zsqrtd.sqrtd`. -/
theorem gaussianLambda_def : gaussianLambda = 1 + (Zsqrtd.sqrtd : GaussianInt) :=
  rfl

end NumberField
