/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The subring `ℤ[1/2]` of `ℚ`

Mathlib does not name `ℤ[1/2]`, but it owns it as the localization of `ℤ` away from `2` realized
inside its fraction field `ℚ`, namely `Localization.subalgebra.ofField ℚ (Submonoid.powers 2)`
(a `Subalgebra ℤ ℚ`). The declaration `Ch7.zHalf` fixes this canonical owner once so that the
source-facing statements of Exercise 7.6.23 and later consumers can share it.
-/

@[expose] public section

namespace Ch7

/-- The subring `ℤ[1/2]` of `ℚ`, realized as the localization of `ℤ` away from `2` inside the
fraction field `ℚ`, i.e. `Localization.subalgebra.ofField ℚ (Submonoid.powers 2)`. -/
public noncomputable def zHalf : Subalgebra ℤ ℚ :=
  Localization.subalgebra.ofField ℚ (Submonoid.powers (2 : ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))

end Ch7

end
