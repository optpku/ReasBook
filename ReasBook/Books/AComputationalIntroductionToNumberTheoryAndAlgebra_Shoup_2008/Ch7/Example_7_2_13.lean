/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_2_19_IntSubring

/-!
# Example 7.2.13: `ℤ` is a subring of `ℚ`

Shoup, Example 7.22 (carried under this item's label `Example 7.2.13`): `ℤ` is a subring of `ℚ`.
In mathlib a subring is the bundled `Subring ℚ`, so the source's concrete subset is the image of
the canonical ring embedding `Int.castRingHom ℚ : ℤ →+* ℚ`, obtained explicitly as
`(Int.castRingHom ℚ).range` rather than by an existential choice.
-/

public section

namespace Ch7

/-- Example 7.2.13: `ℤ` is a subring of `ℚ`; the source's concrete subset is the bundled subring
`intSubringRat`, exported by the foundation module `Ch7.Example_7_2_19_IntSubring`. -/
example : intSubringRat = (Int.castRingHom ℚ).range :=
  intSubringRat_eq_range

end Ch7

end
