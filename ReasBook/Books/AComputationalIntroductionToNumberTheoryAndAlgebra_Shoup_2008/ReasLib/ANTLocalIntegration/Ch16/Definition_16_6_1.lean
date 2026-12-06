/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Field.ZMod

/-!
# Definition 16.6.1: the field of rational functions `F(X)`

Let `F` be a field. The field of fractions of `F[X]` is denoted `F(X)` and is called the field
of rational functions over `F`. In mathlib this field of fractions is `RatFunc F`, with the
scoped notation `F⟮X⟯`; it carries a `Field` instance and is canonically the fraction field of
`F[X]` (`IsFractionRing (Polynomial F) (RatFunc F)`), with the comparison ring equivalence
`RatFunc.toFractionRingRingEquiv F : F⟮X⟯ ≃+* FractionRing F[X]`.

The terminology "rational functions" is slightly unfortunate: elements of `F(X)` induce
functions on points where they are defined (via `RatFunc.eval`), but they are not in general in
bijection with the induced functions.
-/

open Polynomial RatFunc
open scoped RatFunc

public section

variable (F : Type u) [Field F]

/- Definition 16.6.1: for a field `F`, `RatFunc F` denotes the field of rational functions
`F(X)`; it is a field and is the field of fractions of `F[X]`, with a canonical ring equivalence
to `FractionRing F[X]`. -/
#check RatFunc
#check (@RatFunc.instField F _)
#check (inferInstance : IsFractionRing F[X] (RatFunc F))
#check (@RatFunc.toFractionRingRingEquiv F)

/-- The caveat in the definition (PDF p. 447): distinct rational functions
with everywhere-defined evaluations on the finite coefficient field can agree at every point. -/
theorem rationalFunctions_same_values_over_F2 :
    let f : RatFunc (ZMod 2) := RatFunc.X ^ 2 - RatFunc.X
    f ≠ 0 ∧ RatFunc.denom f = 1 ∧
      ∀ x : ZMod 2, RatFunc.eval (RingHom.id (ZMod 2)) x f = 0 := by
  sorry
