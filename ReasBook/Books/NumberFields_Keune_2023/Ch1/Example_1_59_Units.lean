/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

public section

universe u

namespace IsCyclotomicExtension.Rat.Three

open scoped NumberField

variable {K : Type u} [Field K] {ζ : K} [NumberField K]

noncomputable def zeta6 (hζ : IsPrimitiveRoot ζ 3) : (𝓞 K)ˣ :=
  -(IsPrimitiveRoot.isUnit hζ.toInteger_isPrimitiveRoot NeZero.out).unit ^ 2

end IsCyclotomicExtension.Rat.Three
