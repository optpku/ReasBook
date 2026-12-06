/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Units of the Gaussian integers

The Gaussian integers `ℤ[i] = ℤ√(-1)` are `Zsqrtd.sqrtd`-adjoined to `ℤ`. A Gaussian integer
`x = a + b·i` is a unit exactly when its norm `x.norm = a ^ 2 + b ^ 2` is `1`, and the elements
of norm one are precisely `±1` and `±i`. Consequently the group of units of `ℤ[i]` consists of
the four roots of unity `1`, `-1`, `Zsqrtd.sqrtd` and `-Zsqrtd.sqrtd`.
-/

public section

namespace ReasLib.NumberTheory.GaussianInt

/-- A Gaussian integer `x` is a unit if and only if `x = 1`, `x = -1`, `x = Zsqrtd.sqrtd` or
`x = -Zsqrtd.sqrtd`; that is, the units of `ℤ[i]` are exactly `±1` and `±i`. -/
theorem isUnit_iff (x : GaussianInt) :
    IsUnit x ↔ x = 1 ∨ x = -1 ∨ x = Zsqrtd.sqrtd ∨ x = -Zsqrtd.sqrtd :=
  sorry

end ReasLib.NumberTheory.GaussianInt

end
